/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDS
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.Singleton

/-!
# Generator columns of MDS codes

A code is MDS exactly when a set of coordinates of size equal to the
dimension always determines the codeword. For a generator matrix this
is equivalent to independence of each such selection of columns.
-/

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset Matrix

/-- An MDS code is determined by the letters on any set of coordinates of
size equal to its dimension. Conversely, injectivity on every such set implies
the MDS distance bound. -/
theorem isMDSCode_iff_injOn_restrict {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) :
    IsMDSCode C ↔ ∀ S : Finset (Fin n), S.card = Module.finrank F C →
      (C : Set (Fin n → F)).InjOn S.restrict := by
  have hk : Module.finrank F C ≤ n :=
    (Submodule.finrank_le C).trans_eq (Module.finrank_fin_fun F)
  have hd : IsMDSCode C ↔
      ((n - Module.finrank F C + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin n → F)) := by
    rw [le_minDist_iff_hammingNorm]
    refine forall₃_congr fun x _ _ => ?_
    rw [Nat.cast_le]
    change n + 1 ≤ _ + hammingNorm x ↔ _
    omega
  rw [hd, le_minDist_iff_injOn_restrict]
  simp only [Fintype.card_fin]
  refine ⟨fun h S hS => h S (by omega), fun h S hS => ?_⟩
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (s := S) (n := Module.finrank F C) (by omega)
  exact fun x hx y hy hxy => h T hT hx hy (funext fun i => congrFun hxy ⟨i, hTS i.property⟩)

/-- An injective generator presents an MDS code exactly when every selection
of k columns is linearly independent, [Roth2006], Chapter 4, Problem 4.1(1), p. 119. -/
theorem isMDSCode_range_vecMulLinear_iff {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} (G : Matrix (Fin k) (Fin n) F) (hG : Function.Injective G.vecMulLinear) :
    IsMDSCode (LinearMap.range G.vecMulLinear) ↔
      ∀ S : Finset (Fin n), S.card = k → LinearIndependent F (fun j : S => G.col j) := by
  classical
  let C := LinearMap.range G.vecMulLinear
  have hk : Module.finrank F C = k :=
    (LinearMap.finrank_range_of_inj hG).trans (Module.finrank_fin_fun F)
  rw [isMDSCode_iff_injOn_restrict, hk]
  refine forall_congr' fun S => imp_congr_right fun hS => ?_
  let T := G.submatrix id (Subtype.val : S → Fin n)
  have hres (x : Fin k → F) : T.vecMulLinear x = S.restrict (G.vecMulLinear x) := by
    rfl
  have hinj : (C : Set (Fin n → F)).InjOn S.restrict ↔ Function.Injective T.vecMulLinear := by
    constructor
    · intro h x y hxy
      rw [hres, hres] at hxy
      exact hG (h ⟨x, rfl⟩ ⟨y, rfl⟩ hxy)
    · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      exact congrArg G.vecMulLinear (h ((hres x).trans (hxy.trans (hres y).symm)))
  rw [hinj]
  have hdim : Module.finrank F (Fin k → F) = Module.finrank F (S → F) := by
    simp [hS]
  change Function.Injective T.vecMulLinear ↔ LinearIndependent F T.col
  rw [← Matrix.mulVec_injective_iff, ← Matrix.coe_mulVecLin,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm,
    Matrix.coe_vecMulLinear, Matrix.coe_mulVecLin, Matrix.vecMul_surjective_iff_rank_eq_card,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin, Fintype.card_coe, hS]

end Cslib.Code.MacWilliamsGleason
