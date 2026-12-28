/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.Uniform
import Mathlib.Logic.Equiv.Fintype

/-!
# Relative ranks of disjoint blocks in a random order

Give a finite set of positions distinct priorities by a uniform bijection to a finite linear
order. In each block, the inverse sorting permutation sends each index to its relative rank.
These permutations are jointly uniform, even for blocks of different sizes and with unused
positions. The embedding of the disjoint union enforces disjointness. Two copies of the same
two positions, for example, would have perfectly correlated ranks.

This generalizes the two-block argument for the recursive calls of randomized QuickSort.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_block_ranks` gives the joint law for any finite
  family of disjoint blocks.
-/

public section

namespace Cslib.Probability.PMF

/-- The relative ranks of a uniform random order on disjoint blocks are independent uniform
permutations. The embedding `pos` lists each position at most once across all blocks. -/
theorem uniformOfFintype_map_block_ranks {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [LinearOrder β] [Nonempty (α ≃ β)]
    {n : ι → ℕ} (pos : (Σ i, Fin (n i)) ↪ α) :
    (uniformOfFintype (α ≃ β)).map (fun σ i => (Tuple.sort (fun j => σ (pos ⟨i, j⟩)))⁻¹) =
      uniformOfFintype ((i : ι) → Equiv.Perm (Fin (n i))) := by
  apply uniformOfFintype_map_of_mul_shift
  intro c
  let e := (Equiv.Perm.sigmaCongrRight c).viaFintypeEmbedding pos
  refine ⟨e.symm.equivCongr (Equiv.refl β), fun σ => ?_⟩
  funext i
  let u (j : Fin (n i)) := σ (pos ⟨i, j⟩)
  have hu : Function.Injective u :=
    σ.injective.comp (pos.injective.comp sigma_mk_injective)
  have he : (fun j => (e.symm.equivCongr (Equiv.refl β) σ) (pos ⟨i, j⟩)) = u ∘ c i := by
    funext j
    rw [Equiv.equivCongr_apply_apply, Equiv.symm_symm, Equiv.refl_apply]
    exact congrArg σ (Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _)
  rw [he, Pi.mul_apply, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv, eq_inv_mul_iff_mul_eq]
  exact Equiv.ext fun j => hu (congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort
    (f := u) (σ := c i)) j)

end Cslib.Probability.PMF
