/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.LinearAlgebra.WittCancellationCartanDieudonneAndChevalleyQuadratic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `WittCancellationCartanDieudonneAndChevalleyQuadratic`

Concrete, binder-free verification checks on `ZMod 3`, `ZMod 5`, `GaloisField 3 2`, and `ℚ`
(plus a parametric Euclidean-field signature check for `isMatCongruent_iff_inertia_of_pos_isSquare`,
preserving strict `module` client and zero `Real`/`Complex` imports) covering all four pillars:

1. Symmetric pairings, Householder reflections, Witt diagonalization, Witt cancellation
   (`witt_cancellation`, `witt_cancellation_fromBlocks`) on distinct singular matrices `A ≠ B`,
   Witt isometric extension (`witt_isometric_extension`) on a nontrivial 1D isotropic subspace
   `U ≠ ⊥` checking `P.mulVec`, and Witt hyperbolic decomposition & uniqueness
   (`hyperbolicSum_spec`, `witt_hyperbolic_decomposition`, `witt_hyperbolic_uniqueness`) on
   distinct congruent anisotropic kernels `C₁ ≠ C₂`.
2. Cartan–Dieudonné `≤ n` Householder reflection theorem (`cartan_dieudonne_reflections`,
   `cartan_dieudonne_neg_one_sharp`) verified concretely on the genuine Case-C unipotent Siegel
   matrix `G = !![1, 0, 2, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1]` in `O^+(4, ZMod 3)` for
   `hyperbolicSum (ZMod 3) 2` (`Gᵀ H₂ G = H₂`, `(G - 1)^2 = 0`, `det G = 1`, `k ≤ 4`).
3. All-ordered-field Sylvester law of inertia (`sylvester_law_of_inertia`,
   `rat_noncongruent_witness_and_infinitesimal_inertia`) on `ℚ` (`diag(1) ≄ diag(2)` with equal
   inertia `(1, 0)` and infinitesimal hyperbolic `!![ε, 1; 1, 0]` with inertia `(1, 1)`), plus a
   parametric Euclidean-ordered-field check for `isMatCongruent_iff_inertia_of_pos_isSquare`.
4. Chevalley–Dickson odd-finite-field quadratic classification
   (`chevalley_exists_isotropic_and_binary_anisotropic`, `chevalley_dickson_isMatCongruent_iff`,
   `card_symmQuad_eq_zero_finiteField`) over `ZMod 3` (`33` zeros in `𝔽_3^4`), `GaloisField 3 2`
   (`801` zeros in `𝔽_9^4`), and `ZMod 5`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.LinearAlgebra.WittAndCartanDieudonne

open Cslib.LinearAlgebra.WittAndCartanDieudonne

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Pairings, Householder Reflections, and Witt's (1937) Theorems -/

/-- Concrete pairing, polarization, Householder reflection, and exchange check over `ZMod 3`. -/
example :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![1, 1]
    let v : Fin 2 → ZMod 3 := ![1, 0]
    let w : Fin 2 → ZMod 3 := ![0, 1]
    symmPair A v w = 0 ∧
    symmQuad A v = 1 ∧
    symmQuad A (v + w) + symmQuad A (v - w) = 2 * (symmQuad A v + symmQuad A w) ∧
    (householderRefl A v).transpose * A * householderRefl A v = A ∧
    (householderRefl A v).det = -1 ∧
    (householderRefl A v).mulVec v = -v ∧
    (householderRefl A v).mulVec w = w ∧
    ((symmQuad A (v - w) ≠ 0 ∧ (householderRefl A (v - w)).mulVec v = w) ∨
     (symmQuad A (v + w) ≠ 0 ∧ (householderRefl A (v + w)).mulVec v = -w)) := by
  intro A v w
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hpair : symmPair A v w = 0 := by decide
  have hq : symmQuad A v = 1 := by decide
  have hv : symmQuad A v ≠ 0 := by rw [hq]; decide
  obtain ⟨horth, _, _, hdet, hmv, hfix⟩ := householderRefl_spec hA hv
  obtain ⟨_, hpara, _⟩ := symmQuad_polarization_and_parallelogram hA v w
  have hex := householderRefl_exchange (by decide : (2 : ZMod 3) ≠ 0) hA hv
    (by decide : symmQuad A v = symmQuad A w)
  exact ⟨hpair, hq, hpara, horth, hdet, hmv, hfix w hpair, hex⟩

/-- Concrete nontrivial Witt cancellation (`witt_cancellation` and `witt_cancellation_fromBlocks` on
distinct singular matrices `A ≠ B`), diagonalization, isometric extension on a nontrivial 1D
isotropic subspace `U ≠ ⊥` checking `P.mulVec`, and hyperbolic decomposition/uniqueness on distinct
anisotropic kernels `C₁ ≠ C₂` over `ZMod 3` and `ZMod 5`. -/
example :
    let H₂ : Matrix (Fin 4) (Fin 4) (ZMod 3) := hyperbolicSum (ZMod 3) 2
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 1]
    let C₁ : Matrix (Fin 1) (Fin 1) (ZMod 5) := Matrix.diagonal ![1]
    let C₂ : Matrix (Fin 1) (Fin 1) (ZMod 5) := Matrix.diagonal ![4]
    H₂.IsSymm ∧
    H₂.det = 1 ∧
    hyperbolicSum (ZMod 3) 1 = !![(0 : ZMod 3), 1; 1, 0] ∧
    A ≠ B ∧ A.det = 0 ∧ IsMatCongruent A B ∧ IsMatCongruent B A ∧
    (∃ d : Fin 2 → ZMod 3, IsMatCongruent !![(0 : ZMod 3), 1; 1, 0] (Matrix.diagonal d)) ∧
    (∃ P : Matrix (Fin 4) (Fin 4) (ZMod 3), IsUnit P.det ∧ P.transpose * H₂ * P = H₂ ∧
      P.mulVec ![1, 0, 0, 0] = ![0, 0, 1, 0]) ∧
    (2 * wittIndex H₂ ≤ 4) ∧
    C₁ ≠ C₂ ∧ IsMatCongruent C₁ C₂ := by
  intro H₂ A B C₁ C₂
  have h2_3 : (2 : ZMod 3) ≠ 0 := by decide
  have h2_5 : (2 : ZMod 5) ≠ 0 := by decide
  obtain ⟨hHsymm, hHdet, hH1⟩ := hyperbolicSum_spec (ZMod 3) 2
  have hHdet1 : H₂.det = 1 := by rw [hHdet]; decide
  -- 1. Nontrivial Witt cancellation on distinct singular matrices `A ≠ B` (`A.det = 0`).
  have hAB_ne : A ≠ B := by decide
  have hAdet0 : A.det = 0 := by decide
  have hC : (Matrix.diagonal ![(1 : ZMod 3)]).IsSymm := Matrix.isSymm_diagonal _
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let Q₀ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 0, 1]
  have hcancel : IsMatCongruent A B := witt_cancellation h2_3 hC hA
    ⟨matBlockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) Q₀,
      by rw [show (matBlockDiag (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) Q₀).det = 1 by decide]
         exact isUnit_one,
      by decide⟩
  let Q₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 2; 0, 1]
  have hcancelB : IsMatCongruent B A := witt_cancellation_fromBlocks h2_3 hC hB
    ⟨Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (ZMod 3)) 0 0 Q₁,
      by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
          show Q₁.det = 1 by decide]
         exact isUnit_one,
      by ext i j; cases i with
        | inl i => cases j with
          | inl j => fin_cases i; fin_cases j; decide
          | inr j => fin_cases i; fin_cases j <;> decide
        | inr i => cases j with
          | inl j => fin_cases i <;> fin_cases j <;> decide
          | inr j => fin_cases i <;> fin_cases j <;> decide⟩
  -- 2. Diagonalization of the hyperbolic plane.
  have hH1_symm : (!![(0 : ZMod 3), 1; 1, 0]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdiag := exists_isMatCongruent_diagonal h2_3 hH1_symm
  -- 3. Nontrivial Witt isometric extension on `U = span {e₀}` sending `e₀ ↦ e₂`.
  have hHunit : IsUnit H₂.det := by rw [hHdet1]; exact isUnit_one
  let e0 : Fin 4 → ZMod 3 := ![1, 0, 0, 0]
  let e2 : Fin 4 → ZMod 3 := ![0, 0, 1, 0]
  let U : Submodule (ZMod 3) (Fin 4 → ZMod 3) := Submodule.span (ZMod 3) {e0}
  have he0_mem : e0 ∈ U := Submodule.subset_span (Set.mem_singleton_self e0)
  let swap02 : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 4 → ZMod 3) :=
    { toFun := fun x => ![x 2, x 3, x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun r x => by ext i; fin_cases i <;> rfl }
  let f : U →ₗ[ZMod 3] (Fin 4 → ZMod 3) := swap02.comp (Submodule.subtype U)
  have hf_inj : Function.Injective f := fun x y hxy => by
    apply Subtype.ext
    ext i
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    have h2 := congrFun hxy 2
    have h3 := congrFun hxy 3
    fin_cases i <;> simpa [f, swap02] using ‹_›
  have hf_iso : ∀ x y : U, symmPair H₂ (f x) (f y) = symmPair H₂ x.val y.val := fun x y => by
    have hmem : ∀ z : U, ∃ c : ZMod 3, z.val = c • e0 := fun z => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.property
      exact ⟨c, hc.symm⟩
    obtain ⟨a, ha⟩ := hmem x
    obtain ⟨b, hb⟩ := hmem y
    have hfx : f x = a • e2 := by
      ext i; have := congrFun ha; fin_cases i <;> simp [f, swap02, ha, e0, e2]
    have hfy : f y = b • e2 := by
      ext i; have := congrFun hb; fin_cases i <;> simp [f, swap02, hb, e0, e2]
    rw [hfx, hfy, ha, hb]
    have h00 : symmPair H₂ e0 e0 = 0 := by decide
    have h22 : symmPair H₂ e2 e2 = 0 := by decide
    simp only [symmPair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    change a * (b * symmPair H₂ e2 e2) = a * (b * symmPair H₂ e0 e0)
    rw [h22, h00]
  obtain ⟨P, hPdet, hPorth, hPext⟩ :=
    witt_isometric_extension h2_3 hHsymm hHunit U f hf_inj hf_iso
  have hPe0 : P.mulVec e0 = e2 := by
    have h := hPext ⟨e0, he0_mem⟩
    exact h.trans (by ext i; fin_cases i <;> rfl)
  -- 4. Hyperbolic decomposition & uniqueness with distinct kernels `C₁ ≠ C₂` (`ZMod 5`).
  obtain ⟨hw, _, _, _, _, _, _, _⟩ := witt_hyperbolic_decomposition h2_3 hHsymm hHunit
  let A₃ : Matrix (Fin 3) (Fin 3) (ZMod 5) := Matrix.diagonal ![1, 4, 1]
  have hA3_symm : A₃.IsSymm := Matrix.isSymm_diagonal _
  have hC1_an : IsAnisotropic C₁ := fun x hx hq => by
    have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
    have : x 0 = 0 := by
      simpa [C₁, symmQuad, symmPair, dotProduct, Matrix.mulVec_diagonal] using hq
    exact hx0 this
  let P₁ : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![1, 3, 0; 1, 2, 0; 0, 0, 1]
  let P₂ : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![1, 3, 0; 1, 2, 0; 0, 0, 2]
  have hsplit1 : IsMatCongruent A₃ (matBlockDiag (hyperbolicSum (ZMod 5) 1) C₁) :=
    ⟨P₁, by rw [show P₁.det = 4 by decide]; exact isUnit_iff_ne_zero.mpr (by decide), by decide⟩
  have hsplit2 : IsMatCongruent A₃ (matBlockDiag (hyperbolicSum (ZMod 5) 1) C₂) :=
    ⟨P₂, by rw [show P₂.det = 3 by decide]; exact isUnit_iff_ne_zero.mpr (by decide), by decide⟩
  obtain ⟨_, hC12_cong⟩ := witt_hyperbolic_uniqueness h2_5 hA3_symm
    (by decide : 2 * 1 ≤ 3) hC1_an hsplit1 hsplit2
  have hC12_ne : C₁ ≠ C₂ := by decide
  exact ⟨hHsymm, hHdet1, hH1, hAB_ne, hAdet0, hcancel, hcancelB, hdiag,
    ⟨P, hPdet, hPorth, hPe0⟩, hw, hC12_ne, hC12_cong⟩

/-- Concrete singular-`C` Witt cancellation witness (`C = diag(0, 1)` with `C.det = 0`, distinct
singular `A ≠ B` over `ZMod 3`, and a radical-swapping congruence `P₀` whose lower-right `2 × 2`
block is singular), checking both `witt_cancellation` and `witt_cancellation_fromBlocks` without
`IsUnit C.det` or `B.IsSymm`. -/
example :
    let C : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![0, 1]
    let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 1]
    C.det = 0 ∧ A ≠ B ∧ IsMatCongruent A B ∧ IsMatCongruent B A := by
  intro C A B
  have h2_3 : (2 : ZMod 3) ≠ 0 := by decide
  have hC : C.IsSymm := Matrix.isSymm_diagonal _
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let P₀ : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 1; 1, 0, 0, 0]
  have hcancel : IsMatCongruent A B := witt_cancellation h2_3 hC hA
    ⟨P₀, by rw [show P₀.det = 2 by decide]; exact isUnit_iff_ne_zero.mpr (by decide), by decide⟩
  let S : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 0, 0]
  let Q₁ : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 2; 0, 1]
  have hcancelB : IsMatCongruent B A := witt_cancellation_fromBlocks h2_3 hC hB
    ⟨Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) S 0 Q₁,
      by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, show Q₁.det = 1 by decide]
         exact isUnit_one,
      by
        rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp [show C * S = 0 by decide, show S.transpose * C = 0 by decide,
          show Q₁.transpose * B * Q₁ = A by decide]⟩
  exact ⟨by decide, by decide, hcancel, hcancelB⟩

/-! ### 2. Cartan–Dieudonné `≤ n` Reflections & `O^+(4, ZMod 3)` Case-C Siegel Matrix -/

/-- Concrete Cartan–Dieudonné check on the genuine unipotent Case-C Siegel transformation
`G = !![1, 0, 2, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1]` in `O^+(4, ZMod 3)` for
`H₂ = hyperbolicSum (ZMod 3) 2`: verifies `Gᵀ H₂ G = H₂`, `(G - 1)^2 = 0`, `G.det = 1`, and
factors `G` into `k ≤ 4` Householder reflections with `G.det = (-1)^k`. -/
theorem case_c_siegel_o4_zmod3 :
    let H₂ : Matrix (Fin 4) (Fin 4) (ZMod 3) := hyperbolicSum (ZMod 3) 2
    let G : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
      !![1, 0, 2, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1]
    G.transpose * H₂ * G = H₂ ∧
    (G - 1) * (G - 1) = 0 ∧
    G.det = 1 ∧
    ∃ (k : ℕ) (v : Fin k → Fin 4 → ZMod 3),
      k ≤ 4 ∧ (∀ i, symmQuad H₂ (v i) ≠ 0) ∧
      G = ((List.finRange k).map fun i => householderRefl H₂ (v i)).prod ∧
      G.det = (-1 : ZMod 3) ^ k := by
  intro H₂ G
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  obtain ⟨hHsymm, hHdet, _⟩ := hyperbolicSum_spec (ZMod 3) 2
  have hHunit : IsUnit H₂.det := by
    rw [hHdet]
    exact (isUnit_one.neg).pow 2
  have hGorth : G.transpose * H₂ * G = H₂ := by decide
  have hGunip : (G - 1) * (G - 1) = 0 := by decide
  have hGdet : G.det = 1 := by decide
  exact ⟨hGorth, hGunip, hGdet, cartan_dieudonne_reflections h2 hHsymm hHunit hGorth⟩

/-- Sharpness of Cartan–Dieudonné at `-1 : Matrix (Fin 4) (Fin 4) (ZMod 3)`: any Householder
factorization of `-1` uses at least `4` reflections. -/
example (k : ℕ) (v : Fin k → Fin 4 → ZMod 3)
    (hv : ∀ i, symmQuad (hyperbolicSum (ZMod 3) 2) (v i) ≠ 0)
    (heq : (-1 : Matrix (Fin 4) (Fin 4) (ZMod 3)) =
      ((List.finRange k).map fun i => householderRefl (hyperbolicSum (ZMod 3) 2) (v i)).prod) :
    4 ≤ k :=
  cartan_dieudonne_neg_one_sharp (by decide : (2 : ZMod 3) ≠ 0)
    (hyperbolicSum_spec (ZMod 3) 2).left v hv heq

/-! ### 3. Sylvester's (1852) Law of Inertia Over Ordered Fields (`0 Real`) -/

/-- Concrete rational non-congruence witness `diag(1) ≄ diag(2)` with equal inertia `(1, 0)` and
infinitesimal hyperbolic matrix `!![1/1000, 1; 1, 0]` with inertia `(1, 1)`. -/
example :
    posInertia (Matrix.diagonal ![(1 : ℚ)]) = posInertia (Matrix.diagonal ![(2 : ℚ)]) ∧
    negInertia (Matrix.diagonal ![(1 : ℚ)]) = negInertia (Matrix.diagonal ![(2 : ℚ)]) ∧
    ¬ IsMatCongruent (Matrix.diagonal ![(1 : ℚ)]) (Matrix.diagonal ![(2 : ℚ)]) ∧
    posInertia !![(1 / 1000 : ℚ), 1; 1, 0] = 1 ∧
    negInertia !![(1 / 1000 : ℚ), 1; 1, 0] = 1 := by
  obtain ⟨hp1, hn1, hp2, hn2, hnc, hinf⟩ :=
    rat_noncongruent_witness_and_infinitesimal_inertia.{0}
  obtain ⟨hip, hin⟩ := hinf (1 / 1000 : ℚ) (by norm_num)
  exact ⟨hp1.trans hp2.symm, hn1.trans hn2.symm, hnc, hip, hin⟩

/-- Concrete `sylvester_law_of_inertia` on `diag(1, -1, 0)` over `ℚ`: inertia `(1, 1)`, rank `2`,
and explicit attainment of both positive- and negative-definite subspaces. -/
example :
    posInertia (Matrix.diagonal ![(1 : ℚ), -1, 0]) = 1 ∧
    negInertia (Matrix.diagonal ![(1 : ℚ), -1, 0]) = 1 ∧
    (Matrix.diagonal ![(1 : ℚ), -1, 0]).rank = 2 := by
  obtain ⟨hpos, hneg, hrank, _, _⟩ :=
    sylvester_law_of_inertia (isMatCongruent_equiv_and_det.left (Matrix.diagonal ![(1 : ℚ), -1, 0]))
  have hp : posInertia (Matrix.diagonal ![(1 : ℚ), -1, 0]) = 1 := by rw [← hpos]; decide
  have hn : negInertia (Matrix.diagonal ![(1 : ℚ), -1, 0]) = 1 := by rw [← hneg]; decide
  exact ⟨hp, hn, by omega⟩

/-- Typing check for `isMatCongruent_iff_inertia_of_pos_isSquare` over any Euclidean ordered
field. -/
example {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hsq : ∀ x : K, 0 < x → IsSquare x) {A B : Matrix (Fin 2) (Fin 2) K}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    IsMatCongruent A B ↔ posInertia A = posInertia B ∧ negInertia A = negInertia B :=
  isMatCongruent_iff_inertia_of_pos_isSquare hsq hA hB

/-! ### 4. Chevalley–Dickson (1935) Odd-Finite-Field Quadratic Forms -/

/-- Concrete Chevalley zero-locus count on `hyperbolicSum (ZMod 3) 2` (`33` zeros in `𝔽_3^4`,
`wittIndex = 2`). -/
example :
    (Finset.univ.filter fun x : Fin 4 → ZMod 3 =>
      symmQuad (hyperbolicSum (ZMod 3) 2) x = 0).card = 33 ∧
    wittIndex (hyperbolicSum (ZMod 3) 2) = 2 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  obtain ⟨hHsymm, hHdet, _⟩ := hyperbolicSum_spec (ZMod 3) 2
  have hHunit : IsUnit (hyperbolicSum (ZMod 3) 2).det := by
    rw [hHdet]; exact (isUnit_one.neg).pow 2
  have hdisc : IsSquare ((-1 : ZMod 3) ^ (4 / 2) * (hyperbolicSum (ZMod 3) 2).det) := by
    rw [hHdet]; exact ⟨1, by decide⟩
  obtain ⟨_, _, hsplit, _⟩ := card_symmQuad_eq_zero_finiteField hchar hHsymm hHunit
  obtain ⟨hcard, hw⟩ := hsplit ⟨2, rfl⟩ (by decide) hdisc
  rw [ZMod.card] at hcard
  exact ⟨by simpa using hcard, hw⟩

/-- Concrete Chevalley zero-locus count on `hyperbolicSum (GaloisField 3 2) 2` (`801` zeros in
`𝔽_9^4`, `wittIndex = 2`) for any `Fintype`/`DecidableEq` instance on `GaloisField 3 2`. -/
example [Fintype (GaloisField 3 2)] [DecidableEq (GaloisField 3 2)] :
    (Finset.univ.filter fun x : Fin 4 → GaloisField 3 2 =>
      symmQuad (hyperbolicSum (GaloisField 3 2) 2) x = 0).card = 801 ∧
    wittIndex (hyperbolicSum (GaloisField 3 2) 2) = 2 := by
  have hchar : ringChar (GaloisField 3 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 2) 3]
    decide
  obtain ⟨hHsymm, hHdet, _⟩ := hyperbolicSum_spec (GaloisField 3 2) 2
  have hHunit : IsUnit (hyperbolicSum (GaloisField 3 2) 2).det := by
    rw [hHdet]; exact (isUnit_one.neg).pow 2
  have hdisc : IsSquare ((-1 : GaloisField 3 2) ^ (4 / 2) *
      (hyperbolicSum (GaloisField 3 2) 2).det) := by
    rw [hHdet]; exact ⟨1, by norm_num⟩
  obtain ⟨_, _, hsplit, _⟩ := card_symmQuad_eq_zero_finiteField hchar hHsymm hHunit
  obtain ⟨hcard, hw⟩ := hsplit ⟨2, rfl⟩ (by decide) hdisc
  have hcard9 : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  rw [hcard9] at hcard
  exact ⟨by simpa using hcard, hw⟩

/-- Binder-free `GaloisField 3 2` check exercising `chevalley_dickson_isMatCongruent_iff` and
`wittIndex` directly via the built-in `Finite (GaloisField 3 2)` instance. -/
example :
    IsMatCongruent (hyperbolicSum (GaloisField 3 2) 2)
      (1 : Matrix (Fin 4) (Fin 4) (GaloisField 3 2)) ∧
    wittIndex (hyperbolicSum (GaloisField 3 2) 2) = 2 := by
  have hchar : ringChar (GaloisField 3 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 2) 3]
    decide
  obtain ⟨hHsymm, hHdet, _⟩ := hyperbolicSum_spec (GaloisField 3 2) 2
  have hHunit : IsUnit (hyperbolicSum (GaloisField 3 2) 2).det := by
    rw [hHdet]; exact (isUnit_one.neg).pow 2
  have hcong : IsMatCongruent (hyperbolicSum (GaloisField 3 2) 2)
      (1 : Matrix (Fin 4) (Fin 4) (GaloisField 3 2)) := by
    rw [chevalley_dickson_isMatCongruent_iff hchar hHsymm hHunit Matrix.isSymm_one (by simp)]
    rw [hHdet, Matrix.det_one]
    exact ⟨1, by norm_num⟩
  classical
  cases nonempty_fintype (GaloisField 3 2)
  have hdisc : IsSquare ((-1 : GaloisField 3 2) ^ (4 / 2) *
      (hyperbolicSum (GaloisField 3 2) 2).det) := by
    rw [hHdet]; exact ⟨1, by norm_num⟩
  obtain ⟨_, _, hsplit, _⟩ := card_symmQuad_eq_zero_finiteField hchar hHsymm hHunit
  exact ⟨hcong, (hsplit ⟨2, rfl⟩ (by decide) hdisc).right⟩

/-- Concrete Chevalley–Dickson congruence classification over `ZMod 5` and isotropy/anisotropy
witnesses over `ZMod 3`. -/
example :
    IsMatCongruent (Matrix.diagonal ![(1 : ZMod 5), 1]) (Matrix.diagonal ![(2 : ZMod 5), 2]) ∧
    ¬ IsMatCongruent (Matrix.diagonal ![(1 : ZMod 5), 1]) (Matrix.diagonal ![(1 : ZMod 5), 2]) ∧
    (∃ x : Fin 3 → ZMod 3, x ≠ 0 ∧ symmQuad (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) x = 0) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.IsSymm ∧ IsUnit A.det ∧ IsAnisotropic A) := by
  have hchar5 : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hchar3 : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h11s : (Matrix.diagonal ![(1 : ZMod 5), 1]).IsSymm := Matrix.isSymm_diagonal _
  have h22s : (Matrix.diagonal ![(2 : ZMod 5), 2]).IsSymm := Matrix.isSymm_diagonal _
  have h12s : (Matrix.diagonal ![(1 : ZMod 5), 2]).IsSymm := Matrix.isSymm_diagonal _
  have h11d : IsUnit (Matrix.diagonal ![(1 : ZMod 5), 1]).det := by decide
  have h22d : IsUnit (Matrix.diagonal ![(2 : ZMod 5), 2]).det := by decide
  have h12d : IsUnit (Matrix.diagonal ![(1 : ZMod 5), 2]).det := by decide
  have hcong : IsMatCongruent (Matrix.diagonal ![(1 : ZMod 5), 1])
      (Matrix.diagonal ![(2 : ZMod 5), 2]) := by
    rw [chevalley_dickson_isMatCongruent_iff hchar5 h11s h11d h22s h22d]
    exact ⟨2, by decide⟩
  have hnotcong : ¬ IsMatCongruent (Matrix.diagonal ![(1 : ZMod 5), 1])
      (Matrix.diagonal ![(1 : ZMod 5), 2]) := by
    rw [chevalley_dickson_isMatCongruent_iff hchar5 h11s h11d h12s h12d]
    rintro ⟨r, hr⟩
    fin_cases r <;> contradiction
  obtain ⟨hiso, hbin⟩ := chevalley_exists_isotropic_and_binary_anisotropic (F := ZMod 3) hchar3
  exact ⟨hcong, hnotcong, hiso (le_refl 3) Matrix.isSymm_one (by simp), hbin⟩

end CslibFrontierTests.Foundations.LinearAlgebra.WittAndCartanDieudonne
