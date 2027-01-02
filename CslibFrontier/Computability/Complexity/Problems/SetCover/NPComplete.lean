/-
Copyright (c) 2027 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SetCover.IncidenceDual
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Set Cover is NP-complete

`SetCover` (`Cslib.Complexity.SetCover`) asks whether at most `budget` of the listed sets cover
every element of a given ground list; see also [Garey and Johnson, Problem SP5][GareyJohnson1979].
Karp's `SET COVERING` [Karp1972] has no ground list: an instance is a family `{Sⱼ}` and a positive
integer `k`, and it asks for at most `k` members of the family whose union is `⋃ Sⱼ`.
`Cslib.Complexity.SetCovering` is that problem, on the instances
`Cslib.Complexity.SetCoveringInstance` (a family `sets`, as a list, and a budget `k`) encoded by
`Cslib.Complexity.encSetCovering`: it is `SetCover` with the union `sets.flatten` as ground list.

Membership in `NP` is `Cslib.Complexity.SetCover_mem_NP`, through the reduction that adds the union
as ground list. Hardness composes `HittingSet_npHard` with the incidence dual
`Cslib.Complexity.HittingSet.toSetCover`, whose elements to cover are the positions of the listed
subsets. Its candidate sets contain only such positions, so as soon as every position lies in some
candidate set, its ground list has exactly the members of the union of its sets, and it can be
dropped (`Cslib.Complexity.HittingSet.toSetCovering`). Otherwise the dual has no cover, and the
reduction returns the family `[[0]]` with budget `0`, which has none either.

## Main definitions

* `Cslib.Complexity.SetCoveringInstance`, `Cslib.Complexity.encSetCovering`,
  `Cslib.Complexity.SetCovering`: Karp's `SET COVERING`.
* `Cslib.Complexity.HittingSet.toSetCovering`: the reduction from `HittingSet`.

## Main results

* `Cslib.Complexity.polyTimeReducible_HittingSet_SetCover`, `Cslib.Complexity.SetCover_npHard`,
  `Cslib.Complexity.SetCover_npComplete`: Set Cover with a ground list is `NP`-complete.
* `Cslib.Complexity.polyTimeReducible_HittingSet_SetCovering`,
  `Cslib.Complexity.SetCovering_npComplete`: Karp's `SET COVERING` is `NP`-complete.

## References

* [R. M. Karp, *Reducibility among Combinatorial Problems*][Karp1972], problem 6 of the Main
  Theorem (p. 94) and `NODE COVER ∝ SET COVERING` (p. 98).
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979], Problem SP5.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- `HittingSet` reduces to `SetCover` in polynomial time via the incidence dual
`HittingSet.toSetCover`. -/
theorem polyTimeReducible_HittingSet_SetCover :
    PolyTimeReducible encHittingSet encSetCover HittingSet SetCover :=
  ⟨HittingSet.toSetCover, HittingSet.computableInPolyTime_toSetCover,
    fun x => (HittingSet.toSetCover_mem_iff x).symm⟩

/-- `SetCover` is `NP`-hard. -/
theorem SetCover_npHard : NPHard encSetCover SetCover :=
  HittingSet_npHard.trans polyTimeReducible_HittingSet_SetCover

/-- **`SetCover` is `NP`-complete**, with the budget in binary and the ground list given
separately. For Karp's form without a ground list, see `SetCovering_npComplete`. -/
theorem SetCover_npComplete : NPComplete encSetCover SetCover :=
  ⟨SetCover_mem_NP, SetCover_npHard⟩

/-! ### Karp's `SET COVERING` -/

/-- An instance of Karp's `SET COVERING`: a family of sets and a budget. -/
@[ext]
structure SetCoveringInstance where
  /-- The family `{Sⱼ}`, in order; a set may be listed more than once. -/
  sets : List (List ℕ)
  /-- The largest number of members allowed in a cover. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Framed `encNatSetList` followed by binary `encNat`, encoding `SetCoveringInstance`. -/
enc_structure encSetCovering : SetCoveringInstance where
  sets : encNatSetList,
  k : encNat

attribute [fun_prop] encSetCovering_sets_polyTime encSetCovering_k_polyTime
  encSetCovering_mk_polyTime

-- encoded words unchanged: the framed family, then the budget in binary
example (x : SetCoveringInstance) :
    encSetCovering x = encProd encNatSetList encNat (x.sets, x.k) := rfl

/-- **Karp's `SET COVERING`** [Karp1972]: the instances such that at most `k` members of the
family `sets`, taken by position, have the union of `sets` as union. This is `SetCover` with the
union `sets.flatten` as ground list. -/
@[expose] def SetCovering : Set SetCoveringInstance :=
  {x | (⟨⟨x.sets.flatten, x.sets⟩, x.k⟩ : SetCoverInstance) ∈ SetCover}

/-- A set system whose ground list has exactly the members of the union of its sets has the covers
of Karp's instance of its sets. -/
theorem mem_SetCovering_iff_of_mem_ground_iff {S : SetSystem} (k : ℕ)
    (h : ∀ u, u ∈ S.ground ↔ u ∈ S.sets.flatten) :
    (⟨S.sets, k⟩ : SetCoveringInstance) ∈ SetCovering ↔ (⟨S, k⟩ : SetCoverInstance) ∈ SetCover := by
  obtain ⟨g, F⟩ := S
  simp only [SetCovering, Set.mem_ofPred_eq, mem_SetCover_iff, SetSystem.IsCover] at h ⊢
  simp only [h]

/-- Karp's instances reduce to `SetCover` by adding the union of the family as ground list. -/
theorem polyTimeReducible_SetCovering_SetCover :
    PolyTimeReducible encSetCovering encSetCover SetCovering SetCover :=
  ⟨fun x => ⟨⟨x.sets.flatten, x.sets⟩, x.k⟩, by fun_prop, fun _ => Iff.rfl⟩

namespace HittingSet

/-- The candidate sets of the incidence dual contain only positions of the listed subsets, its
ground list. -/
theorem mem_ground_toSetCover {x : HittingSetInstance} {A : List ℕ}
    (hA : A ∈ (toSetCover x).system.sets) {j : ℕ} (hj : j ∈ A) :
    j ∈ (toSetCover x).system.ground := by
  simp only [toSetCover, SetSystem.incidenceDual, List.mem_map] at hA ⊢
  obtain ⟨v, -, rfl⟩ := hA
  exact List.mem_of_mem_filter hj

/-- **The reduction to Karp's `SET COVERING`**: the family of the incidence dual `toSetCover x`
with the same budget when every element to cover lies in one of its sets, and otherwise the family
`[[0]]` with budget `0`, which has no cover. -/
@[expose] def toSetCovering (x : HittingSetInstance) : SetCoveringInstance :=
  if (toSetCover x).system.coverableBool then ⟨(toSetCover x).system.sets, x.k⟩ else ⟨[[0]], 0⟩

/-- The reduction `toSetCovering` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toSetCovering :
    ComputableInPolyTime toSetCovering encHittingSet encSetCovering := by
  fun_prop [toSetCovering]

/-- `toSetCovering` preserves membership: `x` has a hitting set within budget exactly when at
most that many members of the image family have its union as union. -/
theorem toSetCovering_mem_iff (x : HittingSetInstance) :
    toSetCovering x ∈ SetCovering ↔ x ∈ HittingSet := by
  unfold toSetCovering
  rw [← toSetCover_mem_iff x]
  split_ifs with h
  · refine mem_SetCovering_iff_of_mem_ground_iff x.k fun u => ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨C, hC⟩ := (SetSystem.coverableBool_eq_true_iff _).1 h
      obtain ⟨i, -, hui⟩ := hC u hu
      exact List.mem_flatten.2 ⟨_, List.getElem_mem i.isLt, hui⟩
    · obtain ⟨A, hA, huA⟩ := List.mem_flatten.1 hu
      exact mem_ground_toSetCover hA huA
  · refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨C, hC, hk⟩ := mem_SetCover_iff.1 hx
      obtain rfl : C = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
      obtain ⟨i, hi, -⟩ := hC 0 (by simp)
      exact absurd hi (Finset.notMem_empty i)
    · obtain ⟨C, hC, -⟩ := mem_SetCover_iff.1 hx
      exact absurd ((SetSystem.coverableBool_eq_true_iff _).2 ⟨C, hC⟩) h

end HittingSet

/-- `HittingSet` reduces to Karp's `SET COVERING` in polynomial time via
`HittingSet.toSetCovering`. -/
theorem polyTimeReducible_HittingSet_SetCovering :
    PolyTimeReducible encHittingSet encSetCovering HittingSet SetCovering :=
  ⟨HittingSet.toSetCovering, HittingSet.computableInPolyTime_toSetCovering,
    fun x => (HittingSet.toSetCovering_mem_iff x).symm⟩

/-- **Karp's `SET COVERING` is `NP`-complete** [Karp1972, Main Theorem, problem 6], with `k` in
binary and any `k ∈ ℕ`. -/
theorem SetCovering_npComplete : NPComplete encSetCovering SetCovering :=
  ⟨polyTimeReducible_SetCovering_SetCover.mem_NP SetCover_mem_NP,
    HittingSet_npHard.trans polyTimeReducible_HittingSet_SetCovering⟩

end Cslib.Complexity
