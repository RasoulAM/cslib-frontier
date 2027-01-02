/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSGenerator
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Square minors of a systematic MDS generator

When a selection of coordinates of a systematic generator contains an identity
column, vanishing on that coordinate forces the corresponding message symbol
to vanish. The remaining parity coordinates test the square submatrix on the
remaining message symbols.
-/

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset Matrix

private theorem systematic_mds_iff_zero_test
    {F : Type*} [Field F] [DecidableEq F] {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) :
    IsMDSCode (LinearMap.range (((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix
      id finSumFinEquiv.symm).vecMulLinear)) ↔
      ∀ (I : Finset (Fin k)) (J : Finset (Fin r)), I.card + J.card = k →
        ∀ x : Fin k → F, (∀ i ∈ I, x i = 0) → (∀ j ∈ J, (x ᵥ* A) j = 0) →
          x = 0 := by
  classical
  let e : Fin k ⊕ Fin r ≃ Fin (k + r) := finSumFinEquiv
  let G := (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix id e.symm
  let C := LinearMap.range G.vecMulLinear
  have hG (x : Fin k → F) :
      G.vecMulLinear x = (Sum.elim x (x ᵥ* A)) ∘ e.symm := by
    rw [Matrix.vecMulLinear_apply, show G =
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix (Equiv.refl _) e.symm from rfl,
      Matrix.submatrix_vecMul_equiv]
    change (x ᵥ* Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A) ∘ e.symm = _
    rw [Matrix.vecMul_fromCols, Matrix.vecMul_one]
  have hleft (x : Fin k → F) (i : Fin k) : G.vecMulLinear x (e (.inl i)) = x i := by
    simp only [hG, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  have hright (x : Fin k → F) (j : Fin r) : G.vecMulLinear x (e (.inr j)) = (x ᵥ* A) j := by
    simp only [hG, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
  have hGi : Function.Injective G.vecMulLinear := by
    intro x y h
    exact funext fun i => (hleft x i).symm.trans ((congrFun h (e (.inl i))).trans (hleft y i))
  have hk : Module.finrank F C = k :=
    (LinearMap.finrank_range_of_inj hGi).trans (Module.finrank_fin_fun F)
  change IsMDSCode C ↔ _
  rw [isMDSCode_iff_injOn_restrict, hk]
  constructor
  · intro h I J hIJ x hxI hxJ
    let S := (I.disjSum J).map e.toEmbedding
    have hS : S.card = k := by simpa only [S, card_map, card_disjSum] using hIJ
    apply hGi
    rw [map_zero]
    refine h S hS ⟨x, rfl⟩ C.zero_mem ?_
    funext i
    have hi := mem_map_equiv.mp i.property
    have hz : G.vecMulLinear x i.val = 0 := by
      rw [hG]
      rcases hcase : e.symm i.val with j | j
      · simpa only [Function.comp_apply, hcase, Sum.elim_inl] using
          hxI j (inl_mem_disjSum.mp (hcase ▸ hi))
      · simpa only [Function.comp_apply, hcase, Sum.elim_inr] using
          hxJ j (inr_mem_disjSum.mp (hcase ▸ hi))
    exact hz
  · rintro h S hS _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ heq
    let T := S.map e.symm.toEmbedding
    have hT : T.toLeft.card + T.toRight.card = k := by
      rw [card_toLeft_add_card_toRight, card_map, hS]
    have hz (i : S) : G.vecMulLinear (x - y) i.val = 0 := by
      rw [map_sub, Pi.sub_apply, sub_eq_zero]
      exact congrFun heq i
    have hxy : x - y = 0 := h T.toLeft T.toRight hT (x - y)
      (fun i hi => (hleft (x - y) i).symm.trans (hz ⟨_, mem_map_equiv.mp (mem_toLeft.mp hi)⟩))
      (fun j hj => (hright (x - y) j).symm.trans (hz ⟨_, mem_map_equiv.mp (mem_toRight.mp hj)⟩))
    exact congrArg G.vecMulLinear (sub_eq_zero.mp hxy)

/-- The systematic generator [I | A] presents an MDS code exactly when
every square submatrix of A is nonsingular, as in [Roth2006],
Chapter 4, Problem 4.2, p. 119. The sum order puts the identity columns first. -/
theorem isMDSCode_systematic_iff_totallyRegular
    {F : Type*} [Field F] [DecidableEq F] {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) :
    IsMDSCode (LinearMap.range (((Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A).submatrix
      id finSumFinEquiv.symm).vecMulLinear)) ↔
      A.IsTotallyRegular := by
  classical
  rw [systematic_mds_iff_zero_test]
  constructor
  · intro h s f g hf hg
    have hinj : Function.Injective (A.submatrix f g).vecMulLinear := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      let I := univ \ univ.image f
      let J := univ.image g
      have hIJ : I.card + J.card = k := by
        have hfk : (univ.image f).card ≤ k := by
          simpa only [Fintype.card_fin] using card_le_univ (univ.image f)
        simp only [I, J, card_univ_sdiff, Fintype.card_fin, card_image_of_injective _ hf,
          card_univ, card_image_of_injective _ hg] at hfk ⊢
        omega
      have hz : f.extend x 0 = 0 := h I J hIJ (f.extend x 0)
        (fun i hi => Function.extend_apply' _ _ _ (by simpa [I] using (mem_sdiff.mp hi).2))
        (fun j hj => by
          obtain ⟨l, _, rfl⟩ := mem_image.mp hj
          rw [Matrix.extend_zero_vecMul hf]
          exact congrFun hx l)
      exact funext fun i => by simpa only [hf.extend_apply, Pi.zero_apply] using congrFun hz (f i)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.vecMul_injective_iff_isUnit.mp hinj)).ne_zero
  · intro h I J hIJ x hxI hxJ
    let S := univ \ I
    have hcard : S.card ≤ J.card := by
      simp only [S, card_univ_sdiff, Fintype.card_fin]
      omega
    exact h.transpose.eq_zero_of_mulVec_eq_zero hcard
      (fun i hi => hxI i (by simpa [S] using hi))
      (by simpa only [Matrix.mulVec_transpose] using hxJ)

-- The binary repetition code passes the minor criterion. Replacing its
-- parity block by zero fails on the one-by-one minor.
private example :
    let G (A : Matrix (Fin 1) (Fin 1) (ZMod 2)) :=
      (Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) A).submatrix id finSumFinEquiv.symm
    IsMDSCode (LinearMap.range (G 1).vecMulLinear) ∧
      ¬ IsMDSCode (LinearMap.range (G 0).vecMulLinear) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  dsimp only
  rw [isMDSCode_systematic_iff_totallyRegular, isMDSCode_systematic_iff_totallyRegular]
  constructor
  · intro s f g hf _
    have hs : s ≤ 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    cases s with
    | zero => simp
    | succ s =>
      have : s = 0 := by omega
      subst s
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, Subsingleton.elim (f 0) (g 0),
        Matrix.one_apply_eq]
      exact one_ne_zero
  · intro h
    exact h.apply_ne_zero 0 0 rfl

end Cslib.Code.MacWilliamsGleason
