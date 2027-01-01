/-
Copyright (c) 2026 Samuel Schlesinger, Aviv Bar Natan, Christian Reitwiessner,
Edward Lockhart, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Aviv Bar Natan, Christian Reitwiessner, Edward Lockhart, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.AutonneTakagi
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Compound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussJordan
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LewisWeights
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTranspose
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian
import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuadPTFMinimax
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RectPermanent
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UpperTriangularQuadratic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
import CslibFrontier.Foundations.LinearAlgebra.ValuedColumnSelection
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Concrete Boundary and Executable Matrix Tests

Consolidated concrete executable (`decide`) and boundary/counterexample checks for:
- Valued column selection: a unique unit survives, even when a nonunit spans it over the field.
- `Matrix.GaussJordan`: staged elimination and rank over `ZMod 2`.
- `Matrix.PartialTranspose`: asymmetric Kronecker factors distinguishing `partialTransposeRight`,
  `partialTransposeLeft`, and full transpose, plus Hermiticity preservation.
- `Matrix.Pfaffian` and `Pfaffian.Wick`: exact `4 × 4` Pfaffian/Cayley checks, Wick expansion,
  and characteristic-`2` (`ZMod 2`) nonzero-diagonal counterexamples.
- `Matrix.RectPermanent`: concrete `rectPerm`/`rectPermSurj` and Binet–Minc evaluations.
- `Matrix.UpperTriangularQuadratic`: canonical upper-triangular quadratic representatives over
  `ZMod 2` and `ℤ`, plus negative witnesses for dropping transpose or lower-triangular zeroing.
- `Matrix.Compound`: asymmetric `3 × 3` `compoundMatrix 2` minor check distinguishing an entry
  from its transpose (`-6` vs `-35`).
- `Matrix.QuadPTFMinimax`: concrete positive (`optQuadRatio = 1`, `minQuadSpecCorr = 1`) and
  negative (`¬ HasQuadPTF`) `QuadPTFCert` witnesses.
- `Cslib.ForMathlib.Matrix.spikyRank`: negative boundary witnesses showing why
  `[NonAssocSemiring K]` and `[Finite m]` are required for finite spiky decompositions (non-unital
  zero multiplication and infinite block-diagonal Sylvester–Hadamard), plus an exact
  `spikyRank M = 1` witness on `Fin 2 × ℕ`.
- `Matrix.AutonneTakagi`: explicit `2 × 2` Autonne–Takagi factorization of `!![0, 1; 1, 0]`,
  `exists_takagi` on non-Hermitian symmetric `!![0, I; I, 0]`, zero-matrix and `Fin 0`
  boundaries, and negative witness for Hermitian non-symmetric `!![1, I; -I, 1]`.
- `Cslib.ForMathlib.Matrix.exists_lewis_weights_general`: rank-deficient `ℓ_4` witness uniquely
  determining `![1 / 2, 1 / 2, 1]` via the exposed `IsLewisPair` and two-sided `ℓ_4 ↔ ℓ_2` bounds,
  plus a non-Lewis weight counterexample `![1 / 4, 3 / 4, 1]`.
- `Matrix.VertexAdj`: positive edge witness on `[0, 1]^2` and negative non-edge diagonal witnesses
  on `[0, 1]^2` with a redundant `0 ≤ 0` row and on a full-dimensional bounded `5`-polytope.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.LinearAlgebra.MatrixBoundaries

section ValuedColumnSelection

open Cslib.ForMathlib.Valuation

/-- The selected set works for every linear test isolating a single column at valuation one. -/
private theorem mem_selectColumns_of_unique_unit {K Γ₀ ι ρ : Type*} [DivisionRing K]
    [LinearOrderedCommGroupWithZero Γ₀] [Fintype ρ] [LinearOrder ι] [LinearOrder ρ]
    (v : Valuation K Γ₀) {c : ι → ρ → K} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (f : (ρ → K) →ₗ[K] K) (hu : v (f (c i)) = 1)
    (hlt : ∀ j ∈ s, j ≠ i → v (f (c j)) < 1) : i ∈ selectColumns v c s := by
  obtain ⟨hs, _, hg⟩ := selectColumns_spec v c s
  exact mem_of_mem_span_of_forall_lt v (hg i hi) f (hu.trans_ne one_ne_zero)
    fun j hj hji => (hlt j (hs hj) hji).trans_eq hu.symm

-- Over ℚ either column alone spans both, but only 1 works over the 2-adic valuation ring.
example :
    let c : Bool → Fin 1 → ℚ := fun b _ => if b then 1 else 2
    selectColumns (Rat.padicValuation 2) c Finset.univ = {true} := by
  intro c
  obtain ⟨_, hcard, _⟩ := selectColumns_spec (Rat.padicValuation 2) c Finset.univ
  symm
  refine Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ?_) (by simpa using hcard)
  refine mem_selectColumns_of_unique_unit _ (Finset.mem_univ _) (LinearMap.proj 0) ?_ ?_
  · exact map_one _
  · intro j _ hj
    cases j
    · exact (Int.padicValuation_lt_one_iff (p := 2) (x := 2)).mpr (by norm_num)
    · exact (hj rfl).elim

end ValuedColumnSelection

section GaussJordan

open _root_.Matrix _root_.Matrix.GaussJordan

/-- A rank-`2` matrix over `ZMod 2`: the third row is the sum of the first two. -/
private def gf2Example : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 1, 1; 1, 0, 1]

example : pivotRow gf2Example 0 = some 0 := by
  decide +kernel

example : reduce gf2Example = !![1, 0, 1; 0, 1, 1; 0, 0, 0] := by
  decide +kernel

example : gf2Example.rank = 2 := by
  rw [rank_eq_card_reduce_ne_zero]
  decide +kernel

example : reduce (1 : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2)) = 1 := by
  decide +kernel

example : reduce !![(1 : ZMod 2), 1] = !![1, 1] ∧ (!![(1 : ZMod 2), 1]).rank = 1 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [rank_eq_card_reduce_ne_zero]
  decide +kernel

example : stage gf2Example 0 2 0 = 0 := by
  rw [stage_apply_zmod_two]
  decide +kernel

end GaussJordan

section PartialTranspose

open _root_.Matrix Cslib.ForMathlib.Matrix
open scoped Kronecker _root_.Matrix

/-- Concrete asymmetric `2 × 2` Kronecker factors distinguish `partialTransposeRight`,
`partialTransposeLeft`, and full transpose `ᵀ`. -/
example :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 3]
    let B : _root_.Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
    partialTransposeRight (A ⊗ₖ B) (0, 1) (1, 0) = 2 ∧
    partialTransposeLeft (A ⊗ₖ B) (0, 1) (1, 0) = 0 ∧
    partialTransposeLeft (A ⊗ₖ B) (1, 0) (0, 1) = 2 ∧
    (A ⊗ₖ B)ᵀ (1, 0) (0, 1) = -2 ∧
    partialTransposeRight (A ⊗ₖ B) ≠ partialTransposeLeft (A ⊗ₖ B) ∧
    partialTransposeRight (A ⊗ₖ B) ≠ (A ⊗ₖ B)ᵀ ∧
    partialTransposeLeft (A ⊗ₖ B) ≠ (A ⊗ₖ B)ᵀ ∧
    (partialTransposeRight (A ⊗ₖ B)).trace = (A ⊗ₖ B).trace := by
  intro A B
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_,
    partialTransposeRight_trace (A ⊗ₖ B)⟩
  · intro h
    have h0 := congrFun (congrFun h (0, 1)) (1, 0)
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrFun (congrFun h (0, 1)) (1, 0)
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrFun (congrFun h (1, 0)) (0, 1)
    exact absurd h0 (by decide)

/-- A concrete symmetric `4 × 4` bipartite matrix preserves Hermiticity under both partial
transposes while differing from its partial transposes on off-diagonal blocks. -/
example :
    let E : _root_.Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    let H : _root_.Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := E ⊗ₖ Eᵀ + Eᵀ ⊗ₖ E
    H.IsHermitian ∧
    (partialTransposeRight H).IsHermitian ∧
    (partialTransposeLeft H).IsHermitian ∧
    partialTransposeRight H ≠ H := by
  intro E H
  have hH : H.IsHermitian := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide
  refine ⟨hH, isHermitian_partialTransposeRight hH, isHermitian_partialTransposeLeft hH, ?_⟩
  intro h
  have h0 := congrFun (congrFun h (0, 0)) (1, 1)
  exact absurd h0 (by decide)

end PartialTranspose

section PfaffianAndWick

open _root_.Matrix Cslib.ForMathlib.Matrix Cslib.Pfaffian

private def alt4Int : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  _root_.Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 2   | 1, 0 => -2
    | 0, 2 => 3   | 2, 0 => -3
    | 0, 3 => 5   | 3, 0 => -5
    | 1, 2 => 7   | 2, 1 => -7
    | 1, 3 => 11  | 3, 1 => -11
    | 2, 3 => 13  | 3, 2 => -13
    | _, _ => 0

private theorem pfaffian_alt4Int : pfaffian alt4Int = 28 := by
  simp only [pfaffian, show List.finRange (2 * 2) = [0, 1, 2, 3] from rfl,
    wick_cons, contract_cons, contract_nil, wick_nil]
  decide

example : pfaffian alt4Int = 28 ∧ alt4Int.det = 784 ∧
    pfaffian (alt4Int.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) = -28 := by
  have hpf : pfaffian alt4Int = 28 := pfaffian_alt4Int
  have hskew : alt4Intᵀ = -alt4Int := by decide
  have hdiag : ∀ i : Fin (2 * 2), alt4Int i i = 0 := by decide
  have hsq := pfaffian_sq hskew hdiag
  rw [hpf] at hsq
  have hswap := pfaffian_submatrix_perm hskew (Equiv.swap (0 : Fin (2 * 2)) 1)
  rw [hpf, Equiv.Perm.sign_swap (by decide)] at hswap
  exact ⟨hpf, by omega, by simpa using hswap⟩

private def alt4ZMod2 : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
  alt4Int.map (Int.castRingHom (ZMod 2))

example : pfaffian alt4ZMod2 = 0 ∧ alt4ZMod2.det = 0 ∧
    pfaffian (stdSkew (R := ZMod 2) 2) = 1 ∧ (stdSkew (R := ZMod 2) 2).det = 1 := by
  have hpf : pfaffian alt4ZMod2 = 0 := by
    rw [alt4ZMod2, pfaffian_map, pfaffian_alt4Int]
    decide
  have hskew : alt4ZMod2ᵀ = -alt4ZMod2 := by decide
  have hdiag : ∀ i : Fin (2 * 2), alt4ZMod2 i i = 0 := by decide
  have hsq := pfaffian_sq hskew hdiag
  rw [hpf] at hsq
  have hstd_pf : pfaffian (stdSkew (R := ZMod 2) 2) = 1 := pfaffian_stdSkew 2
  have hstd_sq := pfaffian_sq (stdSkew_transpose (R := ZMod 2) 2) (stdSkew_diag (R := ZMod 2) 2)
  rw [hstd_pf] at hstd_sq
  exact ⟨hpf, by simpa using hsq.symm, hstd_pf, by simpa using hstd_sq.symm⟩

/-- Boundary counterexample over `ZMod 2`: `I₂ᵀ = -I₂` without `∀ i, A i i = 0` violates
`Pf(I₂)² = det(I₂)` (`0 ≠ 1`). -/
example :
    ((1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2))ᵀ =
      -(1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2))) ∧
    pfaffian (1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)) ^ 2 ≠
      (1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)).det := by
  have hpf : pfaffian (1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)) = 0 := by
    simp only [pfaffian, show List.finRange (2 * 1) = [0, 1] from rfl, wick_pair]
    decide
  rw [hpf]
  decide

/-- Wick expansion of four entries matches the `4 × 4` Pfaffian formula. -/
example {α R : Type*} [CommRing R] (k : α → α → R) (a b c d : α) :
    wick k [a, b, c, d] = k a b * k c d - k a c * k b d + k a d * k b c := by
  simp only [wick_cons, contract_cons, contract_nil, wick_nil]
  ring

/-- Characteristic-`2` counterexample showing the zero-diagonal hypothesis of
`wick_eq_zero_of_not_nodup` cannot be dropped. -/
example : wick (fun _ _ : Unit => (1 : ZMod 2)) [(), ()] = 1 ∧
    ∀ x y : Unit, (fun _ _ : Unit => (1 : ZMod 2)) y x = -(fun _ _ : Unit => 1) x y :=
  ⟨wick_pair _ () (), by decide⟩

end PfaffianAndWick

section RectPermanent

open Equiv Equiv.Perm Finset _root_.Matrix Cslib.ForMathlib.Matrix

example : rectPerm !![(2 : ℤ), 3] = 5 ∧ rectPermSurj {0} !![(2 : ℤ), 3] = 2 := by
  refine ⟨by rw [rectPerm_eq_sum_injective]; decide, by rw [rectPermSurj_eq_sum_injective]; decide⟩

example : rectPerm !![(1 : ℤ), 2, 3; 4, 5, 6] = 58 ∧
    rectPermSurj {2} !![(1 : ℤ), 2, 3; 4, 5, 6] = 45 ∧
    rectPermSurj {0, 2} !![(1 : ℤ), 2, 3; 4, 5, 6] = 18 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rectPerm_eq_sum_sign_prod_sameCycle]; decide
  · rw [rectPermSurj_eq_sum_sign_prod_sameCycle]; decide
  · rw [rectPermSurj_eq_sum_sign_prod_sameCycle]; decide

example : ∑ π : Perm (Fin 2), sign π • ∏ q : Quotient (SameCycle.setoid π),
      ∑ j, ∏ r with Quotient.mk _ r = q, !![(1 : ℤ), 2, 3; 4, 5, 6] r j = 58 := by
  decide

end RectPermanent

section UpperTriangularQuadratic

open _root_.Matrix Cslib.ForMathlib.Matrix

private def gf2Matrix : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 1; 0, 0, 0; 1, 1, 1]

private def gf2ExpectedUpper : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 0, 1; 0, 0, 1]

private def gf2WithoutTranspose : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 1; 0, 0, 0; 0, 0, 1]

private def gf2WithoutZeroing : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 0, 0; 0, 1, 1]

example :
    gf2Matrixᵀ ≠ gf2Matrix ∧
    upperQuadratic gf2Matrix = gf2ExpectedUpper ∧
    (upperQuadratic gf2Matrix).IsUpperTriangular ∧
    (upperQuadratic gf2Matrix).toQuadraticForm' = gf2Matrix.toQuadraticForm' ∧
    (upperQuadratic gf2Matrix).toQuadraticForm' ![1, 1, 1] = 0 ∧
    (upperQuadratic gf2Matrix).toQuadraticForm' ![0, 0, 1] = 1 := by
  refine ⟨by decide, by decide, isUpperTriangular_upperQuadratic gf2Matrix,
    toQuadraticForm'_upperQuadratic gf2Matrix, ?_, ?_⟩ <;>
    · rw [Cslib.ForMathlib.Matrix.toQuadraticForm'_apply]
      decide

/-- Uniqueness via `IsAlt` and via `toQuadraticForm'`. -/
example : gf2ExpectedUpper = upperQuadratic gf2Matrix := by
  refine eq_upperQuadratic_of_isUpperTriangular_of_toQuadraticForm'_eq (by decide) ?_
  ext v
  fin_cases v <;> decide

/-- Negative witness: dropping the transpose contribution changes the quadratic form. -/
example :
    gf2WithoutTranspose.IsUpperTriangular ∧
    gf2WithoutTranspose.toQuadraticForm' ≠ gf2Matrix.toQuadraticForm' ∧
    ¬ (_root_.Matrix.toLinearMap₂' (ZMod 2) (S₁ := ZMod 2) (S₂ := ZMod 2)
        (gf2WithoutTranspose - gf2Matrix)).IsAlt ∧
    gf2WithoutTranspose ≠ upperQuadratic gf2Matrix := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro h
    have hv := DFunLike.congr_fun h ![0, 1, 1]
    simp only [Cslib.ForMathlib.Matrix.toQuadraticForm'_apply] at hv
    exact absurd hv (by decide)
  · intro hAlt
    exact absurd (eq_upperQuadratic_of_isUpperTriangular_of_isAlt (by decide) hAlt) (by decide)

/-- Negative witness: dropping lower-triangular zeroing keeps the quadratic form but breaks
upper triangularity. -/
example :
    (_root_.Matrix.toLinearMap₂' (ZMod 2) (S₁ := ZMod 2) (S₂ := ZMod 2)
        (gf2WithoutZeroing - gf2Matrix)).IsAlt ∧
    gf2WithoutZeroing.toQuadraticForm' = gf2Matrix.toQuadraticForm' ∧
    ¬ gf2WithoutZeroing.IsUpperTriangular ∧
    gf2WithoutZeroing ≠ upperQuadratic gf2Matrix := by
  have hAlt : (_root_.Matrix.toLinearMap₂' (ZMod 2) (S₁ := ZMod 2) (S₂ := ZMod 2)
      (gf2WithoutZeroing - gf2Matrix)).IsAlt := by
    refine isAlt_toLinearMap₂'_iff.mpr ⟨by decide, by decide⟩
  refine ⟨hAlt, toQuadraticForm'_eq_iff_isAlt_toLinearMap₂'_sub.mpr hAlt, by decide, by decide⟩

/-- Characteristic-zero concrete check over `ℤ`. -/
example :
    let A : _root_.Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, -1; 3, 4, 5; 0, -2, 7]
    upperQuadratic A = !![1, 5, -1; 0, 4, 3; 0, 0, 7] ∧
    upperQuadratic (upperQuadratic A) = upperQuadratic A ∧
    (upperQuadratic A).toQuadraticForm' = A.toQuadraticForm' := by
  intro A
  refine ⟨by decide, upperQuadratic_upperQuadratic A, toQuadraticForm'_upperQuadratic A⟩

end UpperTriangularQuadratic

section Compound

open _root_.Matrix

private theorem coe_ofFinEmbEquiv_symm_pair {a b : Fin 3} (hab : a < b)
    (hc : ({a, b} : Finset (Fin 3)).card = 2) :
    (Set.powersetCard.ofFinEmbEquiv.symm ⟨{a, b}, hc⟩ : Fin 2 → Fin 3) = ![a, b] := by
  have hf : StrictMono (![a, b] : Fin 2 → Fin 3) := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all
  let e : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![a, b] hf
  have hS : (⟨{a, b}, hc⟩ : Set.powersetCard (Fin 3) 2) = Set.powersetCard.ofFinEmbEquiv e := by
    apply Subtype.ext
    ext x
    simp [e, Set.powersetCard.ofFinEmbEquiv, Fin.exists_fin_two, eq_comm]
  rw [hS, Equiv.symm_apply_apply]
  rfl

/-- Concrete asymmetric `compoundMatrix 2` boundary check on a non-diagonal `3 × 3` integer matrix:
the `({0, 2}, {1, 2})` minor of `!![1, 2, 3; 0, 4, 5; 7, 8, 9]` is `2 * 9 - 3 * 8 = -6` (vs `-35`
for the transposed indices). -/
example :
    let M : _root_.Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 0, 4, 5; 7, 8, 9]
    let S : Set.powersetCard (Fin 3) 2 :=
      ⟨{0, 2}, show ({0, 2} : Finset (Fin 3)).card = 2 by decide⟩
    let T : Set.powersetCard (Fin 3) 2 :=
      ⟨{1, 2}, show ({1, 2} : Finset (Fin 3)).card = 2 by decide⟩
    M.compoundMatrix 2 S T = -6 := by
  intro M S T
  rw [compoundMatrix, coe_ofFinEmbEquiv_symm_pair (by decide) _,
    coe_ofFinEmbEquiv_symm_pair (by decide) _, det_fin_two]
  simp [M]

end Compound

section QuadPTFMinimax

open _root_.Matrix Cslib.BitString Cslib.QuadPTF Convexity Finset
open scoped MatrixOrder

/-- Positive witness for `QuadPTFCert`: `id : Bool → Bool` over `Φ b = ![1, signVal b]` achieves
exact minimax ratio `optQuadRatio Φ id = 1` and `minQuadSpecCorr Φ id = 1`. -/
example :
    let boolFeature : Bool → (Fin 2 → ℝ) := fun b => ![1, signVal b]
    HasQuadPTF boolFeature id ∧
      optQuadRatio boolFeature id = 1 ∧ minQuadSpecCorr boolFeature id = 1 := by
  intro boolFeature
  let P : _root_.Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, 1] ![1, 1]
  let Q : _root_.Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, -1] ![1, -1]
  have hP : P.PosSemidef := by
    simpa [P] using _root_.Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 1]
  have hQ : Q.PosSemidef := by
    simpa [Q] using _root_.Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), -1]
  have hB : -(P + Q) ≤ P - Q ∧ P - Q ≤ P + Q := by
    rw [_root_.Matrix.le_iff, _root_.Matrix.le_iff]
    constructor
    · rw [sub_neg_eq_add, show (P - Q) + (P + Q) = (2 : ℝ) • P by
        ext i j
        simp
        ring]
      exact hP.smul (by norm_num)
    · rw [show P + Q - (P - Q) = (2 : ℝ) • Q by
        ext i j
        simp
        ring]
      exact hQ.smul (by norm_num)
  have hm : ∀ b : Bool, 0 < signVal (id b) * (boolFeature b ⬝ᵥ ((P - Q) *ᵥ boolFeature b)) := by
    intro b
    cases b <;> simp [P, Q, boolFeature, dotProduct, mulVec, Fin.sum_univ_two]
  have hr : ∀ b : Bool,
      boolFeature b ⬝ᵥ ((P + Q) *ᵥ boolFeature b) ≤
        1 * (signVal (id b) * (boolFeature b ⬝ᵥ ((P - Q) *ᵥ boolFeature b))) := by
    intro b
    cases b <;> simp [P, Q, boolFeature, dotProduct, mulVec, Fin.sum_univ_two]
  obtain ⟨cert⟩ := quadPTFCert_of_loewner hB.1 hB.2 hm hr
  have hhas : HasQuadPTF boolFeature id := ⟨1, le_rfl, ⟨cert⟩⟩
  have hopt_le : optQuadRatio boolFeature id ≤ 1 :=
    optQuadRatio_le_of_cert le_rfl ⟨cert⟩
  have hle_opt : 1 ≤ optQuadRatio boolFeature id :=
    le_optQuadRatio ⟨1, le_rfl, ⟨cert⟩⟩ fun _ hρ _ => hρ
  have hmin_ge : 1 ≤ minQuadSpecCorr boolFeature id := by
    obtain ⟨μ₀, -, heq⟩ := exists_isMin_quadSpecCorr boolFeature id
    rw [heq]
    simpa using weak_duality_quadPTF cert μ₀
  have hmin_le : minQuadSpecCorr boolFeature id ≤ 1 := (minQuadSpecCorr_mem_Icc _ _).2
  exact ⟨hhas, le_antisymm hopt_le hle_opt, le_antisymm hmin_le hmin_ge⟩

/-- Negative witness: `id : Bool → Bool` over constant `Φ _ _ = 1` has zero signed correlation
under uniform `μ`, so `¬ HasQuadPTF (fun _ _ => 1) id`. -/
example : ¬ HasQuadPTF (fun (_ : Bool) (_ : Fin 1) => (1 : ℝ)) id := by
  rw [hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero]
  push Not
  refine ⟨StdSimplex.ofFintype (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num), ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [signedCorrMatrix, _root_.Matrix.gramMatrix, StdSimplex.weights_ofFintype, vecMulVec]

end QuadPTFMinimax

/-! ### `Cslib.ForMathlib.Matrix.spikyRank` boundary witnesses -/

section SpikyRank

open Matrix Cslib.ForMathlib.Matrix

/-- Negative boundary witness (non-unital scalars): with zero multiplication `a * b = 0` on `ℤ`,
the nonzero `1 × 1` matrix `[[1]]` admits no finite spiky decomposition (explaining why
`Cslib.ForMathlib.Matrix.spikyRank` requires `[NonAssocSemiring K]` rather than bare
`[AddCommMonoid K] [Mul K]`). -/
example :
    let zeroMul : Mul ℤ := ⟨fun _ _ => 0⟩
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 1
    A ≠ 0 ∧ ¬ ∃ (k : ℕ) (S : Fin k → SpikyMatrix (Fin 1) (Fin 1) ℤ),
      (∑ t, @SpikyMatrix.toMatrix (Fin 1) (Fin 1) ℤ zeroMul _ (S t)) = A := by
  intro zeroMul A
  refine ⟨fun h => one_ne_zero (congrFun (congrFun h 0) 0), ?_⟩
  rintro ⟨k, S, hS⟩
  have hzero : ∀ t : Fin k, @SpikyMatrix.toMatrix (Fin 1) (Fin 1) ℤ zeroMul _ (S t) 0 0 = 0 :=
    fun t => by
      simp only [SpikyMatrix.toMatrix_apply]
      split_ifs <;> rfl
  have h0 := congrFun (congrFun hS 0) 0
  rw [Matrix.sum_apply] at h0
  simp only [hzero, Finset.sum_const_zero] at h0
  exact one_ne_zero h0.symm

/-- Negative boundary witness (infinite row index): the infinite block-diagonal Sylvester–Hadamard
matrix over `ℚ` admits no finite spiky decomposition (explaining why
`Cslib.ForMathlib.Matrix.spikyRank` requires `[Finite m]`). -/
example :
    ¬ ∃ (k : ℕ)
      (S : Fin k → SpikyMatrix (Σ d : ℕ, Fin (2 ^ d)) (Σ d : ℕ, Fin (2 ^ d)) ℚ),
      (∑ t, (S t).toMatrix) =
        Matrix.of fun p q =>
          if h : p.1 = q.1 then sylvesterHadamard ℚ p.1 p.2 (h ▸ q.2) else 0 := by
  rintro ⟨k, S, hS⟩
  let d := 6 * k + 1
  let ι : Fin (2 ^ d) → (Σ r : ℕ, Fin (2 ^ r)) := fun i => ⟨d, i⟩
  have hsub : (∑ t : Fin k, ((S t).submatrix ι ι).toMatrix) = sylvesterHadamard ℚ d := by
    ext i j
    have hij := congrFun (congrFun hS (ι i)) (ι j)
    simpa only [Matrix.sum_apply, SpikyMatrix.toMatrix_submatrix, Matrix.submatrix_apply,
      Matrix.of_apply, ι, ↓reduceDIte] using hij
  have hle : spikyRank (sylvesterHadamard ℚ d) ≤ k :=
    spikyRank_le_of_sum_eq (fun t => (S t).submatrix ι ι) hsub
  have hge : d ≤ 6 * spikyRank (sylvesterHadamard ℚ d) := sylvesterHadamard_spikyRank_ge ℚ d
  omega

/-- Positive boundary witness (finite rows, infinite columns): the nonzero rank-1 spiky matrix
`M i j = (i + 1) * (j + 1)` on `Fin 2 × ℕ` over `ℚ` has exact `spikyRank M = 1` (distinguishing it
from `0`). -/
example :
    spikyRank (Matrix.of fun (i : Fin 2) (j : ℕ) => ((i.val + 1) * (j + 1) : ℚ)) = 1 := by
  let M : Matrix (Fin 2) ℕ ℚ := Matrix.of fun i j => ((i.val + 1) * (j + 1) : ℚ)
  have hspiky : IsSpiky M :=
    ⟨⟨fun _ => 0, fun _ => 0, fun i => (i.val + 1 : ℚ), fun j => (j + 1 : ℚ)⟩, by
      ext i j
      simp [M, SpikyMatrix.toMatrix_apply]⟩
  have hle : spikyRank M ≤ 1 := spikyRank_le_one_of_isSpiky hspiky
  have hne : M ≠ 0 := fun h => by
    have h0 := congrFun (congrFun h 0) 0
    simp [M] at h0
  have hpos : 0 < spikyRank M :=
    Nat.pos_of_ne_zero fun hz => hne (spikyRank_eq_zero_iff.mp hz)
  exact le_antisymm hle hpos

end SpikyRank

section AutonneTakagi

open _root_.Matrix

/-- Concrete `2 × 2` Autonne–Takagi witness for the swap matrix `A = !![0, 1; 1, 0]` with explicit
unitary `U = (1 / √2) • !![1, I; 1, -I]` and Takagi values `d = ![1, 1]`, checking `A.IsSymm`,
unitarity of `U`, factorization `A = U * diagonal d * Uᵀ`, Frobenius norm squared `2`,
`A.traceNorm = 2`, `‖A.det‖ = 1`, `A.rank = 2`, and `(A * Aᴴ * A).traceNorm = 2`. -/
example :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    let U : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
      ((Real.sqrt 2)⁻¹ : ℂ) • !![(1 : ℂ), Complex.I; 1, -Complex.I]
    let d : Fin 2 → ℝ := ![1, 1]
    A.IsSymm ∧
    U ∈ unitaryGroup (Fin 2) ℂ ∧
    A = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ ∧
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = 2 ∧
    A.traceNorm = 2 ∧
    ‖A.det‖ = 1 ∧
    A.rank = 2 ∧
    (A * Aᴴ * A).traceNorm = 2 := by
  intro A U d
  have hSymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [_root_.Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, _root_.Matrix.mul_apply, _root_.Matrix.star_apply, Fin.sum_univ_two,
        ← Complex.ofReal_inv] <;>
      ring_nf <;>
      norm_num [hsq2]
  have hEq : A = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, d, _root_.Matrix.mul_apply, _root_.Matrix.vecMul_diagonal, Fin.sum_univ_two,
        ← Complex.ofReal_inv] <;>
      ring_nf <;>
      norm_num [hsq2]
  have hd : ∀ i, 0 ≤ d i := fun i => by fin_cases i <;> norm_num [d]
  have hFrob : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 2 := by
    rw [← Cslib.ForMathlib.Matrix.takagi_sum_sq_eq_frobenius hU hEq]
    norm_num [d, Fin.sum_univ_two]
  have hTrNorm : A.traceNorm = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_traceNorm_eq_sum hU hd hEq]
    norm_num [d, Fin.sum_univ_two]
  have hDet : ‖A.det‖ = 1 := by
    rw [Cslib.ForMathlib.Matrix.takagi_norm_det hU hd hEq]
    simp [d, Fin.prod_univ_two]
  have hRank : A.rank = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_rank hU hd hEq]
    have hfilt : (Finset.univ.filter fun i : Fin 2 => 0 < d i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [d]
    rw [hfilt, Finset.card_fin]
  have hSch3 : (A * Aᴴ * A).traceNorm = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_traceNorm_mul_conjTranspose_mul hU hd hEq]
    norm_num [d, Fin.sum_univ_two]
  exact ⟨hSymm, hU, hEq, hFrob, hTrNorm, hDet, hRank, hSch3⟩

/-- Non-Hermitian complex symmetric matrix `B = !![0, I; I, 0]`: `B.IsSymm` holds,
`¬ B.IsHermitian`, and `Cslib.ForMathlib.Matrix.IsSymm.exists_takagi` yields a unitary `U` and
Takagi values `d` with `d 0 = 1 ∧ d 1 = 1`, `B.traceNorm = 2`, `B.rank = 2`, `‖B.det‖ = 1`, and
`∑ i, ∑ j, ‖B i j‖ ^ 2 = 2`. -/
example :
    let B : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), Complex.I; Complex.I, 0]
    B.IsSymm ∧ ¬ B.IsHermitian ∧
    (∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      B = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ ∧ d 0 = 1 ∧ d 1 = 1) ∧
    B.traceNorm = 2 ∧ B.rank = 2 ∧ ‖B.det‖ = 1 ∧ ∑ i, ∑ j, ‖B i j‖ ^ 2 = 2 := by
  intro B
  have hSymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hNotHerm : ¬ B.IsHermitian := by
    intro hH
    have h01 := congrArg Complex.im (hH.apply 0 1)
    norm_num [B] at h01
  have hdet : ‖B.det‖ = 1 := by simp [B, _root_.Matrix.det_fin_two]
  have hfrob : ∑ i, ∑ j, ‖B i j‖ ^ 2 = 2 := by norm_num [B, Fin.sum_univ_two]
  obtain ⟨U, d, hU, hd, hB⟩ := Cslib.ForMathlib.Matrix.IsSymm.exists_takagi hSymm
  have hprod : d 0 * d 1 = 1 := by
    simpa [Fin.prod_univ_two, hdet] using
      (Cslib.ForMathlib.Matrix.takagi_norm_det hU hd hB).symm
  have hsq : d 0 ^ 2 + d 1 ^ 2 = 2 := by
    simpa [Fin.sum_univ_two] using
      (Cslib.ForMathlib.Matrix.takagi_sum_sq_eq_frobenius hU hB).trans hfrob
  have hdiff : (d 0 - d 1) ^ 2 = 0 := by
    calc
      (d 0 - d 1) ^ 2 = d 0 ^ 2 + d 1 ^ 2 - 2 * (d 0 * d 1) := by ring
      _ = 0 := by rw [hsq, hprod]; norm_num
  have heq : d 0 = d 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have hsq1 : d 0 ^ 2 = 1 := by
    calc
      d 0 ^ 2 = d 0 * d 1 := by rw [pow_two, ← heq]
      _ = 1 := hprod
  have hd0 : d 0 = 1 := by
    rcases sq_eq_one_iff.mp hsq1 with h | h
    · exact h
    · exact absurd (h ▸ hd 0) (by norm_num)
  have hd1 : d 1 = 1 := heq.symm.trans hd0
  have hTrNorm : B.traceNorm = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_traceNorm_eq_sum hU hd hB, Fin.sum_univ_two, hd0, hd1]
    norm_num
  have hRank : B.rank = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_rank hU hd hB]
    have hfilt : (Finset.univ.filter fun i : Fin 2 => 0 < d i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [hd0, hd1]
    rw [hfilt, Finset.card_fin]
  exact ⟨hSymm, hNotHerm, ⟨U, hU, d, hB, hd0, hd1⟩, hTrNorm, hRank, hdet, hfrob⟩

/-- Negative and boundary witnesses: Hermitian non-symmetric `!![1, I; -I, 1]` fails `IsSymm` and
admits no Autonne–Takagi factorization, the zero matrix `0 : Matrix (Fin 2) (Fin 2) ℂ` has rank
`0`, trace norm `0`, and determinant `0`, and `Cslib.ForMathlib.Matrix.IsSymm.exists_takagi` holds
on `Fin 0`. -/
example :
    let C : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), Complex.I; -Complex.I, 1]
    let Z : _root_.Matrix (Fin 2) (Fin 2) ℂ := 0
    C.IsHermitian ∧ ¬ C.IsSymm ∧
    (¬ ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      C = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ) ∧
    Z.IsSymm ∧ Z.rank = 0 ∧ Z.traceNorm = 0 ∧ ‖Z.det‖ = 0 ∧
    (∃ (U : _root_.Matrix (Fin 0) (Fin 0) ℂ) (d : Fin 0 → ℝ),
      U ∈ unitaryGroup (Fin 0) ℂ ∧ (∀ i : Fin 0, 0 ≤ d i) ∧
      (0 : _root_.Matrix (Fin 0) (Fin 0) ℂ) =
        U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ) := by
  intro C Z
  have hCH : C.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hCS : ¬ C.IsSymm := by
    intro hS
    have h01 := congrArg Complex.im (hS.apply 0 1)
    norm_num [C] at h01
  have hCno : ¬ ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      C = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ := by
    rintro ⟨U, d, _, hEq⟩
    apply hCS
    rw [hEq, _root_.Matrix.IsSymm, _root_.Matrix.transpose_mul, _root_.Matrix.transpose_mul,
      _root_.Matrix.transpose_transpose, _root_.Matrix.diagonal_transpose, _root_.Matrix.mul_assoc]
  have hZ : Z.IsSymm := by ext i j; simp [Z]
  have hFin0 := Cslib.ForMathlib.Matrix.IsSymm.exists_takagi
    (_root_.Matrix.IsSymm.ext (A := (0 : _root_.Matrix (Fin 0) (Fin 0) ℂ)) fun i => Fin.elim0 i)
  exact ⟨hCH, hCS, hCno, hZ, by simp [Z], _root_.Matrix.traceNorm_zero, by simp [Z], hFin0⟩

end AutonneTakagi

section LewisWeightsGeneral

open scoped Matrix

private def rankDefLewisV : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0]]

private theorem finrank_span_rankDefLewisV :
    Module.finrank ℝ (Submodule.span ℝ (Set.range rankDefLewisV)) = 2 := by
  let S := Submodule.span ℝ (Set.range rankDefLewisV)
  have hmem : ∀ a c : ℝ, ![a, c, 0] ∈ S := fun a c => by
    have h0 : rankDefLewisV 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have h2 : rankDefLewisV 2 ∈ S := Submodule.subset_span ⟨2, rfl⟩
    have heq : ![a, c, 0] = a • rankDefLewisV 0 + c • rankDefLewisV 2 :=
      funext fun i => by fin_cases i <;> simp [rankDefLewisV]
    rw [heq]
    exact Submodule.add_mem S (Submodule.smul_mem S a h0) (Submodule.smul_mem S c h2)
  have hzero2 : ∀ w ∈ S, w 2 = 0 := fun w hw =>
    Submodule.span_induction (motive := fun w _ => w 2 = 0)
      (fun _ hx => by
        rcases hx with ⟨x, rfl⟩
        fin_cases x <;> rfl)
      rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun c _ _ ha => by simp [ha]) hw
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] S :=
    LinearEquiv.ofLinearMap
      { toFun := fun p => ⟨![p 0, p 1, 0], hmem (p 0) (p 1)⟩
        map_add' := fun p q => Subtype.ext <| funext fun i => by fin_cases i <;> simp
        map_smul' := fun c p => Subtype.ext <| funext fun i => by fin_cases i <;> simp }
      { toFun := fun s => ![s.val 0, s.val 1]
        map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
        map_smul' := fun _ _ => funext fun i => by fin_cases i <;> rfl }
      (LinearMap.ext fun ⟨w, hw⟩ => Subtype.ext <| funext fun i => by
        fin_cases i
        · rfl
        · rfl
        · exact (hzero2 w hw).symm)
      (LinearMap.ext fun p => funext fun i => by fin_cases i <;> rfl)
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Rank-deficient `ℓ_4` witness (`r = 2 < 3`): `exists_lewis_weights_general` returns the unique
Lewis weights `![1 / 2, 1 / 2, 1]` forced by the exposed `IsLewisPair` fixed-point condition and
two-sided `ℓ_4 ↔ ℓ_2` change-of-measure bound. -/
example :
    let v := rankDefLewisV
    let S := Submodule.span ℝ (Set.range v)
    let r := Module.finrank ℝ S
    ∃ (b : Module.Basis (Fin r) ℝ S) (M' : _root_.Matrix (Fin r) (Fin r) ℝ) (w : Fin 3 → ℝ),
      Cslib.ForMathlib.Matrix.IsLewisPair
        (fun x => (b.repr ⟨v x, Submodule.subset_span ⟨x, rfl⟩⟩ : Fin r → ℝ)) 4 M' w ∧
      w 0 = 1 / 2 ∧ w 1 = 1 / 2 ∧ w 2 = 1 := by
  intro v S r
  obtain ⟨b, M', w, hL, hnn, -, hsum, hle1, hbm⟩ :=
    Cslib.ForMathlib.Matrix.exists_lewis_weights_general v (p := 4) (by norm_num)
  have hv01 : v 0 = v 1 := rfl
  have hw01 : w 0 = w 1 := by
    rw [hL.weight_eq 0, hL.weight_eq 1]
    simp only [hv01]
  have hv2_ne : v 2 ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hbm2 := (hbm ![0, 1, 0]).2.1 (by norm_num)
  have hsum4 : ∑ y : Fin 3, |v y ⬝ᵥ (![0, 1, 0] : Fin 3 → ℝ)| ^ (4 : ℝ) = 1 := by
    simp [v, rankDefLewisV, Fin.sum_univ_three, dotProduct]
  have hE2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ
      (_root_.Matrix.gramMatrix v (Cslib.ForMathlib.Matrix.lewisRowWeight v 4 w) *ᵥ
        ![0, 1, 0]) = (w 2) ^ ((1 : ℝ) / 2) := by
    rw [_root_.Matrix.dotProduct_gramMatrix_mulVec, Fin.sum_univ_three,
      Cslib.ForMathlib.Matrix.lewisRowWeight_of_ne_zero v 4 w hv2_ne]
    norm_num [v, rankDefLewisV, dotProduct, Fin.sum_univ_three]
  have hE2_pow : ((w 2) ^ ((1 : ℝ) / 2)) ^ ((4 : ℝ) / 2) = w 2 := by
    rw [← Real.rpow_mul (hnn 2)]
    norm_num
  have hw2_ge : 1 ≤ w 2 := by
    have h1 := hbm2.1
    rw [hsum4, hE2, hE2_pow] at h1
    exact h1
  have hw2 : w 2 = 1 := le_antisymm (hle1 2) hw2_ge
  have hsum' : w 0 + w 1 + w 2 = 2 := by
    rw [finrank_span_rankDefLewisV] at hsum
    simpa [Fin.sum_univ_three] using hsum
  exact ⟨b, M', w, hL, by linarith, by linarith, hw2⟩

/-- Negative witness for `rankDefLewisV` at `p = 4`: the non-Lewis weight `![1 / 4, 3 / 4, 1]`
sums to `2 = rank(v)` yet violates the `ℓ_4 ↔ ℓ_2` bound `∑ |v y ⬝ᵥ u| ^ 4 ≤ E ^ (4 / 2)` at
`u = ![1, 0, 0]`. -/
example :
    let v := rankDefLewisV
    let w' : Fin 3 → ℝ := ![1 / 4, 3 / 4, 1]
    let u : Fin 3 → ℝ := ![1, 0, 0]
    (∑ x, w' x = 2) ∧
    (u ⬝ᵥ (_root_.Matrix.gramMatrix v
      (Cslib.ForMathlib.Matrix.lewisRowWeight v 4 w') *ᵥ u)) ^ ((4 : ℝ) / 2) <
      ∑ y, |v y ⬝ᵥ u| ^ (4 : ℝ) := by
  intro v w' u
  have hsum' : ∑ x, w' x = 2 := by
    simp only [Fin.sum_univ_three, w', Fin.isValue, _root_.Matrix.cons_val_zero,
      _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_two]
    norm_num
  have hv0_ne : v 0 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hv1_ne : v 1 ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hE : u ⬝ᵥ (_root_.Matrix.gramMatrix v
      (Cslib.ForMathlib.Matrix.lewisRowWeight v 4 w') *ᵥ u) =
      (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) + (3 / 4 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [_root_.Matrix.dotProduct_gramMatrix_mulVec, Fin.sum_univ_three,
      Cslib.ForMathlib.Matrix.lewisRowWeight_of_ne_zero v 4 w' hv0_ne,
      Cslib.ForMathlib.Matrix.lewisRowWeight_of_ne_zero v 4 w' hv1_ne]
    norm_num [v, rankDefLewisV, u, w', dotProduct, Fin.sum_univ_three]
  have h14 : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h34 : (3 / 4 : ℝ) ^ ((1 : ℝ) / 2) < 9 / 10 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsum4 : ∑ y : Fin 3, |v y ⬝ᵥ u| ^ (4 : ℝ) = 2 := by
    simp only [Fin.sum_univ_three, v, rankDefLewisV, u, dotProduct, Fin.isValue,
      _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, _root_.Matrix.cons_val_two]
    norm_num
  refine ⟨hsum', ?_⟩
  rw [hE, h14, hsum4, show ((4 : ℝ) / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hnn34 : 0 ≤ (3 / 4 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  nlinarith

end LewisWeightsGeneral

section VertexAdjacency

open _root_.Matrix
open scoped Finset

private def unitSquareA : _root_.Matrix (Fin 4) (Fin 2) ℚ :=
  ![![-1, 0], ![0, -1], ![1, 0], ![0, 1]]

private def unitSquareB : Fin 4 → ℚ := ![0, 0, 1, 1]

/-- Positive adjacency witness: `(0, 0)` and `(1, 0)` are adjacent vertices of `[0, 1]^2`. -/
example : VertexAdj unitSquareA unitSquareB ![0, 0] ![1, 0] := by
  refine vertexAdj_iff.2 ⟨isVertex_iff.2 ⟨?_, ?_⟩, isVertex_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]
  · intro v hv
    have h0 := hv 0 (mem_tightRows.2 (by
      norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]))
    have h1 := hv 1 (mem_tightRows.2 (by
      norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]))
    norm_num [unitSquareA, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exact funext fun i => by fin_cases i <;> norm_num <;> linarith
  · intro k
    fin_cases k <;> norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]
  · intro v hv
    have h1 := hv 1 (mem_tightRows.2 (by
      norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]))
    have h2 := hv 2 (mem_tightRows.2 (by
      norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]))
    norm_num [unitSquareA, mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
    exact funext fun i => by fin_cases i <;> norm_num <;> linarith
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro v hv
    have h1 := hv 1
      (mem_tightRows.2 (by
        norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]))
      (mem_tightRows.2 (by
        norm_num [unitSquareA, unitSquareB, mulVec, dotProduct, Fin.sum_univ_two]))
    norm_num [unitSquareA, mulVec, dotProduct, Fin.sum_univ_two] at h1
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp
      linarith

private def redundantSquareA : _root_.Matrix (Fin 5) (Fin 2) ℚ :=
  ![![-1, 0], ![0, -1], ![1, 0], ![0, 1], ![0, 0]]

private def redundantSquareB : Fin 5 → ℚ := ![0, 0, 1, 1, 0]

/-- Negative witness (redundant row `0 ≤ 0` on `[0, 1]^2`): `(0, 0)` and `(1, 1)` are vertices
sharing row `4` (`2 ≤ #(inter) + 1`), yet are not adjacent under the 1D-kernel `VertexAdj`. -/
example :
    let x : Fin 2 → ℚ := ![0, 0]
    let y : Fin 2 → ℚ := ![1, 1]
    IsVertex redundantSquareA redundantSquareB x ∧
    IsVertex redundantSquareA redundantSquareB y ∧
    Fintype.card (Fin 2) ≤
      #(tightRows redundantSquareA redundantSquareB x ∩
        tightRows redundantSquareA redundantSquareB y) + 1 ∧
    ¬ VertexAdj redundantSquareA redundantSquareB x y := by
  intro x y
  refine ⟨isVertex_iff.2 ⟨fun k => by
      fin_cases k <;>
        norm_num [redundantSquareA, redundantSquareB, x, mulVec, dotProduct, Fin.sum_univ_two],
      fun v hv => ?_⟩,
    isVertex_iff.2 ⟨fun k => by
      fin_cases k <;>
        norm_num [redundantSquareA, redundantSquareB, y, mulVec, dotProduct, Fin.sum_univ_two],
      fun v hv => ?_⟩, ?_, fun hadj => ?_⟩
  · have h0 := hv 0 (mem_tightRows.2 (by
      norm_num [redundantSquareA, redundantSquareB, x, mulVec, dotProduct, Fin.sum_univ_two]))
    have h1 := hv 1 (mem_tightRows.2 (by
      norm_num [redundantSquareA, redundantSquareB, x, mulVec, dotProduct, Fin.sum_univ_two]))
    norm_num [redundantSquareA, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exact funext fun i => by fin_cases i <;> norm_num <;> linarith
  · have h2 := hv 2 (mem_tightRows.2 (by
      norm_num [redundantSquareA, redundantSquareB, y, mulVec, dotProduct, Fin.sum_univ_two]))
    have h3 := hv 3 (mem_tightRows.2 (by
      norm_num [redundantSquareA, redundantSquareB, y, mulVec, dotProduct, Fin.sum_univ_two]))
    norm_num [redundantSquareA, mulVec, dotProduct, Fin.sum_univ_two] at h2 h3
    exact funext fun i => by fin_cases i <;> norm_num <;> linarith
  · have h4 : (4 : Fin 5) ∈
        tightRows redundantSquareA redundantSquareB x ∩
        tightRows redundantSquareA redundantSquareB y :=
      Finset.mem_inter.2 ⟨mem_tightRows.2 (by
        norm_num [redundantSquareA, redundantSquareB, x, mulVec, dotProduct, Fin.sum_univ_two]),
        mem_tightRows.2 (by
        norm_num [redundantSquareA, redundantSquareB, y, mulVec, dotProduct, Fin.sum_univ_two])⟩
    have hpos : 0 < #(tightRows redundantSquareA redundantSquareB x ∩
        tightRows redundantSquareA redundantSquareB y) := Finset.card_pos.2 ⟨_, h4⟩
    simpa only [Fintype.card_fin] using Nat.succ_le_of_lt (Nat.succ_lt_succ hpos)
  · obtain ⟨t, ht⟩ := (vertexAdj_iff.1 hadj).2.2.2 ![1, 0] fun k hkx hky => by
      have hx' := mem_tightRows.1 hkx
      have hy' := mem_tightRows.1 hky
      fin_cases k <;>
        norm_num [redundantSquareA, redundantSquareB, x, y, mulVec, dotProduct,
          Fin.sum_univ_two] at *
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    norm_num [x, y] at h0 h1
    linarith

private def apexPolytopeA : _root_.Matrix (Fin 9) (Fin 5) ℚ :=
  ![![-1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, -1], ![0, 0, -1, 0, -1], ![0, 0, 0, 1, -1], ![0, 0, 0, -1, -1],
    ![0, 0, 0, 0, 1]]

private def apexPolytopeB : Fin 9 → ℚ := ![0, 1, 0, 1, 0, 0, 0, 0, 1]

/-- The `5`-polytope `apexPolytopeA *ᵥ x ≤ apexPolytopeB` is full-dimensional (strict interior point
`(1/2, 1/2, 0, 0, 1/2)`) and bounded (trivial recession cone). -/
example :
    (∀ k : Fin 9, (apexPolytopeA *ᵥ ![1 / 2, 1 / 2, 0, 0, 1 / 2]) k < apexPolytopeB k) ∧
    (∀ v : Fin 5 → ℚ, apexPolytopeA *ᵥ v ≤ 0 → v = 0) := by
  refine ⟨fun k => by
      fin_cases k <;>
        norm_num [apexPolytopeA, apexPolytopeB, mulVec, dotProduct, Fin.sum_univ_five],
    fun v hv => ?_⟩
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have h4 := hv 4
  have h5 := hv 5
  have h6 := hv 6
  have h7 := hv 7
  have h8 := hv 8
  norm_num [apexPolytopeA, mulVec, dotProduct,
    Fin.sum_univ_five] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hv4_ge : 0 ≤ v 4 := by linarith
  have h40 : v 4 = 0 := by linarith
  exact funext fun i => by fin_cases i <;> norm_num <;> linarith

/-- Degenerate `5`-polytope witness: `(0,0,0,0,0)` and `(1,1,0,0,0)` are vertices sharing the `4`
apex-facet rows `{4, 5, 6, 7}` (`5 ≤ 4 + 1`), yet `[x, y]` is a square-face diagonal and
`¬ VertexAdj apexPolytopeA apexPolytopeB x y`. -/
example :
    let x : Fin 5 → ℚ := ![0, 0, 0, 0, 0]
    let y : Fin 5 → ℚ := ![1, 1, 0, 0, 0]
    IsVertex apexPolytopeA apexPolytopeB x ∧
    IsVertex apexPolytopeA apexPolytopeB y ∧
    Fintype.card (Fin 5) ≤
      #(tightRows apexPolytopeA apexPolytopeB x ∩
        tightRows apexPolytopeA apexPolytopeB y) + 1 ∧
    ¬ VertexAdj apexPolytopeA apexPolytopeB x y := by
  intro x y
  have hsub : ({4, 5, 6, 7} : Finset (Fin 9)) ⊆
      tightRows apexPolytopeA apexPolytopeB x ∩ tightRows apexPolytopeA apexPolytopeB y := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_inter.2 ⟨mem_tightRows.2 (by
          norm_num [apexPolytopeA, apexPolytopeB, x, mulVec, dotProduct, Fin.sum_univ_five]),
        mem_tightRows.2 (by
          norm_num [apexPolytopeA, apexPolytopeB, y, mulVec, dotProduct, Fin.sum_univ_five])⟩
  refine ⟨isVertex_iff.2 ⟨fun k => by
        fin_cases k <;>
          norm_num [apexPolytopeA, apexPolytopeB, x, mulVec, dotProduct, Fin.sum_univ_five],
      fun v hv => ?_⟩,
    isVertex_iff.2 ⟨fun k => by
        fin_cases k <;>
          norm_num [apexPolytopeA, apexPolytopeB, y, mulVec, dotProduct, Fin.sum_univ_five],
      fun v hv => ?_⟩, ?_, fun hadj => ?_⟩
  · have h0 := hv 0 (mem_tightRows.2 (by
      norm_num [apexPolytopeA, apexPolytopeB, x, mulVec, dotProduct, Fin.sum_univ_five]))
    have h2 := hv 2 (mem_tightRows.2 (by
      norm_num [apexPolytopeA, apexPolytopeB, x, mulVec, dotProduct, Fin.sum_univ_five]))
    have h4 := hv 4 (Finset.mem_inter.1 (hsub (by decide))).1
    have h5 := hv 5 (Finset.mem_inter.1 (hsub (by decide))).1
    have h6 := hv 6 (Finset.mem_inter.1 (hsub (by decide))).1
    norm_num [apexPolytopeA, mulVec, dotProduct, Fin.sum_univ_five] at h0 h2 h4 h5 h6
    exact funext fun i => by fin_cases i <;> norm_num <;> linarith
  · have h1 := hv 1 (mem_tightRows.2 (by
      norm_num [apexPolytopeA, apexPolytopeB, y, mulVec, dotProduct, Fin.sum_univ_five]))
    have h3 := hv 3 (mem_tightRows.2 (by
      norm_num [apexPolytopeA, apexPolytopeB, y, mulVec, dotProduct, Fin.sum_univ_five]))
    have h4 := hv 4 (Finset.mem_inter.1 (hsub (by decide))).2
    have h5 := hv 5 (Finset.mem_inter.1 (hsub (by decide))).2
    have h6 := hv 6 (Finset.mem_inter.1 (hsub (by decide))).2
    norm_num [apexPolytopeA, mulVec, dotProduct, Fin.sum_univ_five] at h1 h3 h4 h5 h6
    exact funext fun i => by fin_cases i <;> norm_num <;> linarith
  · have hcard := Finset.card_le_card hsub
    have h4 : #({4, 5, 6, 7} : Finset (Fin 9)) = 4 := by decide
    rw [h4] at hcard
    rw [Fintype.card_fin]
    omega
  · obtain ⟨t, ht⟩ := (vertexAdj_iff.1 hadj).2.2.2 ![1, 0, 0, 0, 0] fun k hkx hky => by
      have hx' := mem_tightRows.1 hkx
      have hy' := mem_tightRows.1 hky
      fin_cases k <;>
        norm_num [apexPolytopeA, apexPolytopeB, x, y, mulVec, dotProduct,
          Fin.sum_univ_five] at *
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    norm_num [x, y] at h0 h1
    linarith

end VertexAdjacency

end CslibFrontierTests.Foundations.LinearAlgebra.MatrixBoundaries
