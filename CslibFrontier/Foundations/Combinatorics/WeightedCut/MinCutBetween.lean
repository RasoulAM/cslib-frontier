/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimum cuts between two vertices of a weighted multigraph

For a weighted multigraph `W : V → V → ℕ` (`Cslib.WeightedCut.IsMultigraph`) and vertices `s` and
`t`, the minimum `s`–`t` cut weight `λ(s, t) = Cslib.WeightedCut.minCutBetween W s t : ℕ∞` is the
least weight `cutWeight W X` of a vertex set `X` containing `s` and missing `t` (and `⊤` when
`s = t`, since no cut separates a vertex from itself).
By max-flow min-cut it is the value of a maximum `s`–`t` flow; see
`CslibFrontier.Algorithms.Lean.GomoryHu.WeightedCut`.

The cut function `X ↦ cutWeight W X` is submodular, and posimodular for a multigraph (symmetric
`W`). The values `λ` satisfy the ultrametric triangle inequality
`λ(u, w) ≥ min (λ(u, v)) (λ(v, w))`, the basic fact behind Gomory–Hu trees ([GomoryHu1961];
[Schrijver2003], Section 15.4).

## Main definitions

* `Cslib.WeightedCut.minCutBetween`: the minimum `s`–`t` cut weight `λ(s, t)`.

## Main results

* `Cslib.WeightedCut.exists_cutWeight_eq_minCutBetween`: for `s ≠ t`, some set containing `s` and
  missing `t` has weight `λ(s, t)`.
* `Cslib.WeightedCut.le_minCutBetween_iff`: `m ≤ λ(s, t)` exactly when every set containing `s`
  and missing `t` weighs at least `m`.
* `Cslib.WeightedCut.minCutBetween_comm`: `λ(s, t) = λ(t, s)` for a multigraph.
* `Cslib.WeightedCut.cutWeight_union_add_cutWeight_inter_le_of_nonneg`: submodularity of the cut
  function of weights nonnegative off the diagonal in an ordered additive monoid, and its `ℕ`
  case `Cslib.WeightedCut.cutWeight_union_add_cutWeight_inter_le`.
* `Cslib.WeightedCut.cutWeight_sdiff_add_cutWeight_sdiff_le_of_symm`: posimodularity of the cut
  function of symmetric weights nonnegative off the diagonal, and its multigraph case
  `Cslib.WeightedCut.cutWeight_sdiff_add_cutWeight_sdiff_le`.
* `Cslib.WeightedCut.min_le_minCutBetween`: the triangle inequality
  `min (λ(u, v)) (λ(v, w)) ≤ λ(u, w)`.

## References

* [GomoryHu1961]
* [Schrijver2003]
-/

public section

namespace Cslib.WeightedCut

variable {V : Type*} [Fintype V] [DecidableEq V]

section Ordered

variable {M : Type*} [AddCommMonoid M]

/-- For symmetric weights, the complement `Xᶜ` of a cut weighs as much as `X`. -/
theorem cutWeight_compl_of_symm {W : V → V → M} (hW : ∀ u v, W u v = W v u) (X : Finset V) :
    cutWeight W Xᶜ = cutWeight W X := by
  rw [Finset.compl_eq_univ_sdiff, cutWeight_univ_sdiff_of_symm hW]

variable [PartialOrder M] [IsOrderedAddMonoid M]

/-- The cut function of weights nonnegative off the diagonal is submodular.
This holds for directed weights as well. -/
theorem cutWeight_union_add_cutWeight_inter_le_of_nonneg (W : V → V → M)
    (hW : ∀ u v, u ≠ v → 0 ≤ W u v) (A B : Finset V) :
    cutWeight W (A ∪ B) + cutWeight W (A ∩ B) ≤ cutWeight W A + cutWeight W B := by
  have key : ∀ C : Finset V, cutWeight W C =
      ∑ u, ∑ v, if u ∈ C ∧ v ∉ C then W u v else 0 := by
    intro C
    unfold cutWeight
    calc ∑ u ∈ C, ∑ v ∈ Finset.univ \ C, W u v
        = ∑ u ∈ C, ∑ v, if v ∉ C then W u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      _ = ∑ u, if u ∈ C then ∑ v, (if v ∉ C then W u v else 0) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ C
          · simp only [hu, ite_true, true_and]
          · simp only [hu, ite_false, false_and, Finset.sum_const_zero]
  rw [key, key, key, key, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases huv : u = v
  · subst v
    simp only [and_not_self, ite_false, add_zero, le_refl]
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;> by_cases hvA : v ∈ A <;>
    by_cases hvB : v ∈ B <;> simp [huA, huB, hvA, hvB, hW u v huv]

/-- The cut function of symmetric weights nonnegative off the diagonal is posimodular:
`w(δ(A \ B)) + w(δ(B \ A)) ≤ w(δ(A)) + w(δ(B))`. -/
theorem cutWeight_sdiff_add_cutWeight_sdiff_le_of_symm {W : V → V → M}
    (hWs : ∀ u v, W u v = W v u) (hWn : ∀ u v, u ≠ v → 0 ≤ W u v) (A B : Finset V) :
    cutWeight W (A \ B) + cutWeight W (B \ A) ≤ cutWeight W A + cutWeight W B := by
  have h := cutWeight_union_add_cutWeight_inter_le_of_nonneg W hWn A Bᶜ
  have hu : A ∪ Bᶜ = (B \ A)ᶜ := Finset.ext fun _ => by simp; tauto
  rw [cutWeight_compl_of_symm hWs B, ← Finset.sdiff_eq_inter_compl, hu,
    cutWeight_compl_of_symm hWs] at h
  rwa [add_comm (cutWeight W (A \ B))]

end Ordered

/-- The weight of the complement `Xᶜ` of a cut of a multigraph is the weight of `X`. -/
theorem cutWeight_compl' {W : V → V → ℕ} (hW : IsMultigraph W) (X : Finset V) :
    cutWeight W Xᶜ = cutWeight W X :=
  cutWeight_compl_of_symm hW.1 X

/-- The cut function is submodular: `w(δ(A ∪ B)) + w(δ(A ∩ B)) ≤ w(δ(A)) + w(δ(B))`. Symmetry of
`W` is not needed. -/
theorem cutWeight_union_add_cutWeight_inter_le (W : V → V → ℕ) (A B : Finset V) :
    cutWeight W (A ∪ B) + cutWeight W (A ∩ B) ≤ cutWeight W A + cutWeight W B :=
  cutWeight_union_add_cutWeight_inter_le_of_nonneg W (fun _ _ _ => Nat.zero_le _) A B

/-- The cut function of a multigraph is posimodular:
`w(δ(A \ B)) + w(δ(B \ A)) ≤ w(δ(A)) + w(δ(B))`. -/
theorem cutWeight_sdiff_add_cutWeight_sdiff_le {W : V → V → ℕ} (hW : IsMultigraph W)
    (A B : Finset V) :
    cutWeight W (A \ B) + cutWeight W (B \ A) ≤ cutWeight W A + cutWeight W B :=
  cutWeight_sdiff_add_cutWeight_sdiff_le_of_symm hW.1 (fun _ _ _ => Nat.zero_le _) A B

/-- The minimum `s`–`t` cut weight `λ(s, t)` of a weighted multigraph `W`: the least weight of a
vertex set containing `s` and missing `t`, and `⊤` when `s = t` (no separating cut exists). -/
noncomputable def minCutBetween (W : V → V → ℕ) (s t : V) : ℕ∞ :=
  ⨅ (X : Finset V) (_ : s ∈ X) (_ : t ∉ X), ((cutWeight W X : ℕ) : ℕ∞)

theorem minCutBetween_le_cutWeight (W : V → V → ℕ) {s t : V} {X : Finset V} (hs : s ∈ X)
    (ht : t ∉ X) : minCutBetween W s t ≤ cutWeight W X :=
  iInf_le_of_le X (iInf_le_of_le hs (iInf_le _ ht))

@[simp]
theorem minCutBetween_self (W : V → V → ℕ) (s : V) : minCutBetween W s s = ⊤ := by
  simp only [minCutBetween, iInf_eq_top]
  exact fun _ hs hns => absurd hs hns

/-- For distinct `s` and `t`, the minimum `s`–`t` cut weight is attained. -/
theorem exists_cutWeight_eq_minCutBetween (W : V → V → ℕ) {s t : V} (hst : s ≠ t) :
    ∃ X : Finset V, s ∈ X ∧ t ∉ X ∧ ↑(cutWeight W X) = minCutBetween W s t := by
  obtain ⟨X, hs, ht, hX⟩ := Nat.sInf_mem
    (s := {k | ∃ X : Finset V, s ∈ X ∧ t ∉ X ∧ cutWeight W X = k})
    ⟨_, {s}, Finset.mem_singleton_self s, fun h => hst (Finset.mem_singleton.mp h).symm, rfl⟩
  refine ⟨X, hs, ht, le_antisymm ?_ (minCutBetween_le_cutWeight W hs ht)⟩
  simp only [minCutBetween, le_iInf_iff]
  exact fun Y hsY htY => ENat.natCast_le_natCast.mpr (hX ▸ Nat.sInf_le ⟨Y, hsY, htY, rfl⟩)

/-- `minCutBetween W s t` is `⊤` if and only if `s = t`. -/
theorem minCutBetween_eq_top_iff (W : V → V → ℕ) {s t : V} :
    minCutBetween W s t = ⊤ ↔ s = t := by
  refine ⟨fun h => by_contra fun hst => ?_, fun h => h ▸ minCutBetween_self W s⟩
  obtain ⟨X, _, _, hX⟩ := exists_cutWeight_eq_minCutBetween W hst
  exact ENat.natCast_ne_top (cutWeight W X) (hX.trans h)

theorem le_minCutBetween_iff (W : V → V → ℕ) {s t : V} (m : ℕ∞) :
    m ≤ minCutBetween W s t ↔ ∀ X : Finset V, s ∈ X → t ∉ X → m ≤ cutWeight W X := by
  simp only [minCutBetween, le_iInf_iff]

/-- A set containing `s` and missing `t` is a minimum `s`–`t` cut exactly when its weight is at
most that of every such set. -/
theorem cutWeight_eq_minCutBetween_iff (W : V → V → ℕ) {s t : V} {X : Finset V} (hs : s ∈ X)
    (ht : t ∉ X) :
    ↑(cutWeight W X) = minCutBetween W s t ↔
      ∀ Y : Finset V, s ∈ Y → t ∉ Y → cutWeight W X ≤ cutWeight W Y :=
  ⟨fun hX _ hsY htY => ENat.natCast_le_natCast.mp (hX ▸ minCutBetween_le_cutWeight W hsY htY),
    fun h =>
      le_antisymm
        ((le_minCutBetween_iff W _).mpr fun Y hsY htY => ENat.natCast_le_natCast.mpr (h Y hsY htY))
        (minCutBetween_le_cutWeight W hs ht)⟩

/-- The minimum cut weight between two vertices of a multigraph is symmetric. -/
theorem minCutBetween_comm {W : V → V → ℕ} (hW : IsMultigraph W) (s t : V) :
    minCutBetween W s t = minCutBetween W t s := by
  have key : ∀ a b : V, minCutBetween W b a ≤ minCutBetween W a b := fun a b =>
    (le_minCutBetween_iff W _).mpr fun X ha hb => by
      rw [← cutWeight_compl' hW]
      exact minCutBetween_le_cutWeight W (Finset.mem_compl.mpr hb)
        (fun h => Finset.mem_compl.mp h ha)
  exact le_antisymm (key t s) (key s t)

/-- **Triangle inequality** for minimum cuts ([GomoryHu1961]): for any `u`, `v`, `w`,
`min (λ(u, v)) (λ(v, w)) ≤ λ(u, w)`. A cut separating `u` from `w` separates `v` from `u` or
from `w`. Symmetry of `W` is not needed. -/
theorem min_le_minCutBetween (W : V → V → ℕ) (u v w : V) :
    min (minCutBetween W u v) (minCutBetween W v w) ≤ minCutBetween W u w := by
  refine (le_minCutBetween_iff W _).mpr fun X hu hw => ?_
  by_cases hv : v ∈ X
  · exact (min_le_right _ _).trans (minCutBetween_le_cutWeight W hv hw)
  · exact (min_le_left _ _).trans (minCutBetween_le_cutWeight W hu hv)

/-- Among the three values `λ(u, v)`, `λ(v, w)`, `λ(u, w)` of a multigraph, the minimum is
attained at least twice: if `λ(u, v) < λ(v, w)` then `λ(u, w) = λ(u, v)`. -/
theorem minCutBetween_eq_of_lt {W : V → V → ℕ} (hW : IsMultigraph W) {u v w : V}
    (h : minCutBetween W u v < minCutBetween W v w) :
    minCutBetween W u w = minCutBetween W u v := by
  have h1 : minCutBetween W u v ≤ minCutBetween W u w :=
    (min_eq_left h.le) ▸ min_le_minCutBetween W u v w
  have h2 : min (minCutBetween W u w) (minCutBetween W v w) ≤ minCutBetween W u v :=
    minCutBetween_comm hW w v ▸ min_le_minCutBetween W u w v
  exact le_antisymm ((min_le_iff.mp h2).resolve_right (not_le_of_gt h)) h1

end Cslib.WeightedCut
