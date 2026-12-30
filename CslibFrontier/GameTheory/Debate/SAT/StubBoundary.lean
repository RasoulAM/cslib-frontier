/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Configurations
public import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
import CslibFrontier.Foundations.Combinatorics.Subsets.PermImageCount

/-!
# The first moment of odd boundary counts

For any fixed set of rows the matching sends its stubs to a uniform subset of the same size.
Summing over those rows gives equation (1) of [HeckettCostaWaldchen2026, Appendix A.2, p. 32].

Both boundary estimates use the count before normalization by the number of permutations.

## Main definitions

* `oddStubs`
* `stubBoundary`
* `stubMatrix`

## Main results

* `stubBoundary_firstMoment`
* `mem_stubBoundary_iff`
* `stubBoundary_eq_parityBoundary`
* `stubMatrix_symm`
* `stubMatrix_eq_parityCoeffMatrix`

## References

* [HeckettCostaWaldchen2026, A.1 and A.2, (1), pp. 31 to 32]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

/-- Columns holding an odd number of the specified stubs. -/
@[expose] def oddStubs (T : Finset (Fin N × Fin 3)) : Finset (Fin N) :=
  {a | #{t | (a, t) ∈ T} % 2 = 1}

/-- Odd boundary counting edges with their multiplicities, even before simplicity is imposed. -/
@[expose] def stubBoundary (σ : Equiv.Perm (Fin N × Fin 3)) (C : Finset (Fin N)) :
    Finset (Fin N) := oddStubs ((C ×ˢ univ).image σ)

private theorem hits_one {σ : Equiv.Perm (Fin N × Fin 3)} (h : doubledPairs σ = 0)
    (i a : Fin N) :
    #{t : Fin 3 | (σ (i, t)).1 = a} = if stubGraph σ i a then 1 else 0 := by
  let S : Finset (Fin 3) := {t : Fin 3 | (σ (i, t)).1 = a}
  have hm : #S < 2 := by
    by_contra! hh
    exact (card_pos.mpr ⟨(i, a), mem_filter.mpr ⟨mem_univ _, hh⟩⟩ :
      0 < doubledPairs σ).ne' h
  have hp : 0 < #S ↔ stubGraph σ i a := by
    simp only [S, card_pos, Finset.Nonempty, mem_filter, mem_univ, true_and, stubGraph]
  change #S = _
  split_ifs with he
  · exact le_antisymm (Nat.le_of_lt_succ hm) (hp.mpr he)
  · exact Nat.eq_zero_of_not_pos (mt hp.mp he)

private theorem column_count (σ : Equiv.Perm (Fin N × Fin 3)) (C : Finset (Fin N))
    (a : Fin N) :
    #{t : Fin 3 | (a, t) ∈ (C ×ˢ univ).image σ} =
      ∑ i ∈ C, #{t : Fin 3 | (σ.symm (a, t)).1 = i} := by
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_image, ← Equiv.eq_symm_apply,
    exists_eq_right, mem_product, and_true]

/-- On simple matchings the multigraph boundary is the usual parity boundary of the rows. -/
theorem stubBoundary_eq_parityBoundary {σ : Equiv.Perm (Fin N × Fin 3)}
    (h : CubicBipartite (stubGraph σ)) (C : Finset (Fin N)) :
    stubBoundary σ C = parityBoundary (fun i => {a | stubGraph σ i a}) C := by
  have hs := (doubledPairs_symm σ).trans ((cubicBipartite_stubGraph_iff σ).mp h)
  ext a
  simp only [stubBoundary, oddStubs, mem_filter, mem_univ, true_and, mem_parityBoundary,
    column_count, hits_one hs, stubGraph_symm, ← card_filter]

/-- Binary biadjacency matrix with edge multiplicities reduced modulo two. -/
@[expose] def stubMatrix (σ : Equiv.Perm (Fin N × Fin 3)) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun i a => (#{t : Fin 3 | (σ (i, t)).1 = a} : ZMod 2)

open Matrix in
/-- Reversing the matching transposes the binary matrix. -/
theorem stubMatrix_symm (σ : Equiv.Perm (Fin N × Fin 3)) :
    stubMatrix σ.symm = (stubMatrix σ)ᵀ := by
  ext i a
  simp only [stubMatrix, of_apply, transpose_apply, card_stubs_symm]

/-- For simple matchings every edge has multiplicity one. -/
theorem stubMatrix_eq_parityCoeffMatrix {σ : Equiv.Perm (Fin N × Fin 3)}
    (h : CubicBipartite (stubGraph σ)) :
    stubMatrix σ = parityCoeffMatrix (stubGraph σ) := by
  ext i a
  simp only [stubMatrix, Matrix.of_apply, hits_one ((cubicBipartite_stubGraph_iff σ).mp h),
    parityCoeffMatrix, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

open Matrix in
/-- Multiplying by the transpose records precisely the odd boundary of the support. -/
theorem mem_stubBoundary_iff (σ : Equiv.Perm (Fin N × Fin 3)) (x : Fin N → ZMod 2) (a : Fin N) :
    a ∈ stubBoundary σ {i | x i ≠ 0} ↔ ((stubMatrix σ)ᵀ *ᵥ x) a = 1 := by
  simp only [stubBoundary, oddStubs, mem_filter, mem_univ, true_and, column_count,
    card_stubs_symm, ← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd, Nat.cast_sum, sum_filter,
    mulVec, dotProduct, transpose_apply, stubMatrix, of_apply]
  have h (u v : ZMod 2) : (if v ≠ 0 then u else 0) = u * v := by
    revert u v
    decide
  simp only [Nat.cast_ite, Nat.cast_zero, h]

variable (N k : ℕ) (P : Finset (Fin N) → Prop) [DecidablePred P]

/-- The first moment before division by the number of permutations. Each allowed
image has the two factorials as its fibre size. For `k > N` there are no row sets. -/
theorem stubBoundary_firstMoment :
    ∑ σ : Equiv.Perm (Fin N × Fin 3),
      #{C ∈ powersetCard k univ | P (stubBoundary σ C)} =
      N.choose k * (#{T ∈ powersetCard (3 * k) univ | P (oddStubs T)} *
        (3 * k).factorial * (3 * N - 3 * k).factorial) := by
  simp only [card_filter]
  rw [sum_comm]
  have hc : #(powersetCard k (univ : Finset (Fin N))) = N.choose k := by simp
  rw [← hc]
  refine sum_const_nat fun C hC => ?_
  simp only [← card_filter]
  have h := Cslib.ForMathlib.Finset.card_filter_perm_image
    (C ×ˢ (univ : Finset (Fin 3))) (fun T => P (oddStubs T))
  simpa only [stubBoundary, card_product, (mem_powersetCard.mp hC).2, card_univ, Fintype.card_prod,
    Fintype.card_fin, mul_comm k 3, mul_comm N 3] using! h

end

end Cslib.GameTheory.Debate.SAT
