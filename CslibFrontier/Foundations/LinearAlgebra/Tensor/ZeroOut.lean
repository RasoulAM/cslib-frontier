/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: zeroing out blocks of a tensor)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.LevelBlock

/-!
# Zeroing out to blocks that form a matching

The zeroing-out step of the laser method ([Coppersmith and Winograd][CoppersmithWinograd1990],
§6, pp. 258–259; [Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.3) keeps a family of blocks of
a tensor `U` and sets all other variables to zero. When the kept blocks form a *matching*, in the
sense that no nonzero coefficient of `U` joins the `x`-block of one kept block with the `y`-block or
`z`-block of another, the result is the direct sum of the kept blocks
(`Cslib.Tensor.isRestriction_dsum_levelBlock`). The blocks of a tensor power are tensor products of
blocks (`Cslib.Tensor.levelBlock_tpow`), and so are the blocks of a tensor product
(`Cslib.Tensor.levelBlock_tprod`).

## Main results

* `Cslib.Tensor.isRestriction_dsum_levelBlock`: the direct sum of a matching family of blocks is
  a restriction of the tensor.
* `Cslib.Tensor.levelBlock_tpow`: the block of `U^{⊗ n}` at a triple of label sequences is the
  tensor product of the blocks of `U` at the positions.
* `Cslib.Tensor.levelBlock_tprod`: the block of `A ⊗ B` for product labels is the tensor product
  of the blocks.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §6
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  Appendix A.3
-/

public section

namespace Cslib.Tensor

open Matrix

variable {R X Y Z I J L : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- **Zeroing out to a matching family of blocks** ([Coppersmith and
Winograd][CoppersmithWinograd1990], §6): let `ax i`, `ay i`, `az i` be the labels of the kept
block `i`. If every nonzero coefficient of `U` whose `x`-, `y`- and `z`-labels are those of the
kept blocks `i`, `j`, `k` has `i = j = k`, then the direct sum of the kept blocks is a restriction
of `U`. -/
theorem isRestriction_dsum_levelBlock [CommSemiring R] [Fintype X] [Fintype Y] [Fintype Z]
    {ι : Type*} [DecidableEq ι] (U : Tensor R X Y Z) (lx : X → I) (ly : Y → J)
    (lz : Z → L) (ax : ι → I) (ay : ι → J) (az : ι → L)
    (hm : ∀ x y z i j k, lx x = ax i → ly y = ay j → lz z = az k → U x y z ≠ 0 → i = j ∧ j = k) :
    IsRestriction (dsum fun i => levelBlock lx ly lz (ax i, ay i, az i) U) U := by
  classical
  refine ⟨Matrix.of fun x' (p : ι × X) => if p.2 = x' ∧ lx p.2 = ax p.1 then 1 else 0,
    Matrix.of fun y' (q : ι × Y) => if q.2 = y' ∧ ly q.2 = ay q.1 then 1 else 0,
    Matrix.of fun (r : ι × Z) z' => if r.2 = z' ∧ lz r.2 = az r.1 then 1 else 0, ?_⟩
  funext ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
  simp only [restrict, Matrix.of_apply, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dsum_apply, levelBlock_apply,
    Prod.mk.injEq]
  by_cases hU : U x y z = 0
  · simp [hU]
  · by_cases h : lx x = ax i ∧ ly y = ay j ∧ lz z = az k
    · obtain ⟨rfl, rfl⟩ := hm x y z i j k h.1 h.2.1 h.2.2 hU
      simp [h]
    · simp only [not_and_or] at h
      rcases h with h | h | h <;> simp [h] <;> grind

/-- **The blocks of a tensor power are tensor products of blocks**: for the label functions
`x ↦ lx ∘ x`, `y ↦ ly ∘ y`, `z ↦ lz ∘ z` on `U^{⊗ n}`, the block at `(α, β, γ)` is
`⊗_t U_{(α t, β t, γ t)}`. -/
theorem levelBlock_tpow [CommMonoidWithZero R] {n : ℕ} (U : Tensor R X Y Z) (lx : X → I)
    (ly : Y → J) (lz : Z → L) (α : Fin n → I) (β : Fin n → J) (γ : Fin n → L) :
    levelBlock (fun x : Fin n → X => lx ∘ x) (fun y : Fin n → Y => ly ∘ y)
        (fun z : Fin n → Z => lz ∘ z) (α, β, γ) (tpow n U) =
      tprodPi fun t => levelBlock lx ly lz (α t, β t, γ t) U := by
  funext x y z
  simp only [levelBlock_apply, tpow_apply, tprodPi_apply, Prod.mk.injEq]
  by_cases h : ∀ t, lx (x t) = α t ∧ ly (y t) = β t ∧ lz (z t) = γ t
  · rw [ite_eq_left ⟨funext fun t => (h t).1, funext fun t => (h t).2.1, funext fun t => (h t).2.2⟩]
    exact Finset.prod_congr rfl fun t _ => (ite_eq_left (h t)).symm
  · simp only [not_forall] at h
    obtain ⟨t, ht⟩ := h
    rw [ite_eq_right fun h' => ht ⟨congrFun h'.1 t, congrFun h'.2.1 t, congrFun h'.2.2 t⟩]
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm

/-- **The blocks of a tensor product are tensor products of blocks**: for the product labels
`Prod.map lx lx'`, `Prod.map ly ly'`, `Prod.map lz lz'`, the block of `A ⊗ B` at
`((i, i'), (j, j'), (k, k'))` is `A_{(i, j, k)} ⊗ B_{(i', j', k')}`. -/
theorem levelBlock_tprod [MulZeroClass R] {X' Y' Z' I' J' L' : Type*} [DecidableEq I']
    [DecidableEq J'] [DecidableEq L'] (A : Tensor R X Y Z) (B : Tensor R X' Y' Z') (lx : X → I)
    (ly : Y → J) (lz : Z → L) (lx' : X' → I') (ly' : Y' → J') (lz' : Z' → L') (i : I) (j : J)
    (k : L) (i' : I') (j' : J') (k' : L') :
    levelBlock (Prod.map lx lx') (Prod.map ly ly') (Prod.map lz lz') ((i, i'), (j, j'), (k, k'))
        (tprod A B) =
      tprod (levelBlock lx ly lz (i, j, k) A) (levelBlock lx' ly' lz' (i', j', k') B) := by
  funext x y z
  simp only [levelBlock_apply, tprod_apply, Prod.ext_iff, Prod.map_fst, Prod.map_snd]
  by_cases h : lx x.1 = i ∧ ly y.1 = j ∧ lz z.1 = k
  · by_cases h' : lx' x.2 = i' ∧ ly' y.2 = j' ∧ lz' z.2 = k'
    · rw [ite_eq_left ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, h.2.2, h'.2.2⟩, ite_eq_left h,
        ite_eq_left h']
    · rw [ite_eq_right (by tauto), ite_eq_right h', mul_zero]
  · rw [ite_eq_right (by tauto), ite_eq_right h, zero_mul]

end Cslib.Tensor
