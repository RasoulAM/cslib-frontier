/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Tactic.Group

/-!
# Windowed String Isomorphism Semantics and Algebraic Reductions

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It formalizes the pure-math semantics of Luks's and Babai's
windowed string-isomorphism problem in Mathlib's left-coset convention for `Equiv.Perm`:

* **String relabeling and matching:** `relabel g x u = x (g⁻¹ u)` matches Mathlib's
  `Equiv.Perm.arrowAction` (`relabel_eq_smul`), and `Matches W g x y` asserts
  `∀ u ∈ W, x u = y (g u)` without inverting `g`.
* **Invariant windows and stabilizers:** `IsInvariant G W`, `FixesPointwise G W`,
  `pointwiseStab G W`, finite-window generator invariance (`isInvariant_closure_iff`), and
  invariance of `MulAction.orbit G u`.
* **Solution cosets and automorphisms:** `iso W σ G x y` is the set of matching permutations in
  the left coset `σ • G`, and `aut hW x` is the automorphism subgroup on a `G`-invariant window
  `W`. The solution-coset theorem (`iso_eq_smul_aut`) shows that every nonempty solution set is a
  single left coset `τ • aut hW x`, and `iso_eq_smul_iso_one` normalizes an arbitrary coset shift
  `σ` onto the target string `y ∘ σ`.
* **Structured answers and core reductions:** `PermCoset` and `IsoAnswer` package semantic
  solutions with named fields (no bare tuples). On top of `IsoAnswer.IsCorrect`, we prove
  sequential window reduction (`IsoAnswer.IsCorrect.union_ofCoset`, `seqUnion`), subgroup
  branching and subgroup reconstruction (`IsLeftCover`, `eq_closure_of_leftCoset_eq_iUnion`,
  `IsoAnswer.IsCorrect.combineBranches`), window restriction (`restrictHom`, `iso_eq_of_restrict`),
  and block-system reduction (`IsBlockPartition`, `PermutesBlocks`, `blockKernel`,
  `iso_eq_iUnion_of_blockKernel`).

## Main definitions

* `Cslib.GroupTheory.StringIso.relabel`, `Matches`: left permutation action on strings and
  windowed string matching.
* `Cslib.GroupTheory.StringIso.IsLeftCover`, `IsLeftTransversal`: left-coset covers and
  transversals of a subgroup.
* `Cslib.GroupTheory.StringIso.IsInvariant`, `FixesPointwise`, `pointwiseStab`, `IsTransitiveOn`:
  window invariance, pointwise fixing, pointwise stabilizers, and window transitivity.
* `Cslib.GroupTheory.StringIso.iso`, `aut`: windowed string-isomorphism solution set and
  automorphism subgroup.
* `Cslib.GroupTheory.StringIso.PermCoset`, `IsoAnswer`, `IsoAnswer.IsCorrect`: named-field
  semantic coset answers and their correctness predicate.
* `Cslib.GroupTheory.StringIso.seqUnion`, `IsoAnswer.combineBranches`, `restrictHom`,
  `IsBlockPartition`, `PermutesBlocks`, `blockKernel`: sequential, branching, restriction, and
  block-system reduction structures.

## Main results

* `Cslib.GroupTheory.StringIso.IsLeftTransversal.disjoint`,
  `IsLeftTransversal.existsUnique_mem`: pairwise coset disjointness and unique coset membership
  for left transversals.
* `Cslib.GroupTheory.StringIso.eq_closure_of_leftCoset_eq_iUnion`: reconstructs a subgroup from a
  coset expressed as a union of branch cosets.
* `Cslib.GroupTheory.StringIso.isInvariant_closure_iff`: for a finite window, subgroup invariance
  reduces to forward invariance on generators.
* `Cslib.GroupTheory.StringIso.iso_eq_smul_aut`, `iso_eq_smul_iso_one`: the solution-coset
  theorem and coset-shift normalization.
* `Cslib.GroupTheory.StringIso.IsoAnswer.IsCorrect.union_ofCoset`,
  `IsoAnswer.IsCorrect.combineBranches`, `IsoAnswer.branchSubgroup_append_singleton`,
  `IsoAnswer.branchSubgroup_singleton`: soundness of sequential window processing, subgroup
  branch combination, and incremental branch-subgroup updates.
* `Cslib.GroupTheory.StringIso.iso_eq_of_restrict`, `iso_eq_iUnion_of_blockKernel`,
  `IsBlockPartition.existsUnique_mem`, `PermutesBlocks.normal_blockKernel`: exact lifting from
  restricted window actions, block-partition uniqueness, normality of the block kernel, and
  block-system kernel decomposition.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically the source files
  lean/GraphIso/Semantics/Action.lean, lean/GraphIso/Semantics/Coset.lean,
  lean/GraphIso/Semantics/Window.lean, lean/GraphIso/Semantics/StringIso.lean,
  lean/GraphIso/Reductions/Sequential.lean, lean/GraphIso/Reductions/Subgroup.lean,
  lean/GraphIso/Reductions/Restriction.lean, and lean/GraphIso/Reductions/Blocks.lean.
  Modifications (Apache-2.0 Section 4(b)): consolidated into `Cslib.GroupTheory.StringIso` on Lean
  4.38, replaced bare product `Answer` tuples with named-field `PermCoset` and `IsoAnswer`
  structures, reused Mathlib's `fixingSubgroup`, `MulAction.orbit`, `mem_leftCoset_iff`,
  `mem_own_leftCoset`, and `mem_leftCoset`, generalized block systems to arbitrary domain types
  without executable `WinData` dependencies, minimized `@[expose]`, and added scoped `simp`/`grind`
  and structural block/transversal APIs.
* [Babai2017GraphIsomorphism]: string-isomorphism framework and reductions (tracking issue
  `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: permutation-group actions, cosets, orbits, and blocks.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.StringIso

open Equiv
open scoped Pointwise

/-! ### 1. Permutations acting on strings -/

section Action

variable {Ω α : Type*}

/-- Relabel a string by a permutation: `(relabel g x) u = x (g⁻¹ u)`, so the symbol at position
`u` moves to position `g u`. -/
@[expose] def relabel (g : Perm Ω) (x : Ω → α) : Ω → α :=
  fun u => x (g⁻¹ u)

/-- Evaluation formula for `relabel`. -/
@[simp, scoped grind =] theorem relabel_apply (g : Perm Ω) (x : Ω → α) (u : Ω) :
    relabel g x u = x (g⁻¹ u) :=
  rfl

/-- Evaluating `relabel g x` at `g u` recovers `x u`. -/
@[scoped grind =] theorem relabel_apply_self (g : Perm Ω) (x : Ω → α) (u : Ω) :
    relabel g x (g u) = x u := by
  simp only [relabel_apply]
  exact congrArg x (Equiv.symm_apply_apply g u)

/-- Relabeling by the identity permutation leaves a string unchanged. -/
@[simp, scoped grind =] theorem relabel_one (x : Ω → α) : relabel 1 x = x :=
  rfl

/-- Composition law for string relabeling. -/
@[simp, scoped grind =] theorem relabel_mul (g h : Perm Ω) (x : Ω → α) :
    relabel (g * h) x = relabel g (relabel h x) := by
  funext u
  simp only [relabel_apply, mul_inv_rev, Perm.mul_apply]

/-- `relabel` agrees with Mathlib's `Equiv.Perm.arrowAction`. -/
theorem relabel_eq_smul (g : Perm Ω) (x : Ω → α) :
    letI : MulAction (Perm Ω) (Ω → α) := arrowAction
    g • x = relabel g x :=
  rfl

/-- `Matches W g x y`: the permutation `g` carries the string `x` to the string `y` on the window
`W`, i.e., `x u = y (g u)` for every `u ∈ W`. -/
def Matches (W : Set Ω) (g : Perm Ω) (x y : Ω → α) : Prop :=
  ∀ u ∈ W, x u = y (g u)

instance [Fintype Ω] [DecidableEq α] (W : Set Ω) [DecidablePred (· ∈ W)] (g : Perm Ω)
    (x y : Ω → α) : Decidable (Matches W g x y) :=
  inferInstanceAs (Decidable (∀ u ∈ W, x u = y (g u)))

/-- Pointwise characterization of `Matches`. -/
theorem matches_iff {W : Set Ω} {g : Perm Ω} {x y : Ω → α} :
    Matches W g x y ↔ ∀ u ∈ W, x u = y (g u) := by
  rfl

/-- Matching is antitone in the window. -/
theorem Matches.mono {W V : Set Ω} {g : Perm Ω} {x y : Ω → α} (h : Matches V g x y)
    (hWV : W ⊆ V) : Matches W g x y :=
  fun u hu => h u (hWV hu)

/-- Every permutation matches any pair of strings on the empty window. -/
@[simp] theorem matches_empty (g : Perm Ω) (x y : Ω → α) : Matches ∅ g x y :=
  fun _ hu => hu.elim

/-- The identity permutation matches every string to itself on any window. -/
@[simp] theorem matches_self_one (W : Set Ω) (x : Ω → α) : Matches W 1 x x :=
  fun _ _ => rfl

/-- Matching on a union of windows splits into matching on each piece. -/
@[simp, scoped grind =] theorem matches_union {W₁ W₂ : Set Ω} {g : Perm Ω} {x y : Ω → α} :
    Matches (W₁ ∪ W₂) g x y ↔ Matches W₁ g x y ∧ Matches W₂ g x y := by
  simp only [Matches, Set.mem_union]
  exact ⟨fun h => ⟨fun u hu => h u (Or.inl hu), fun u hu => h u (Or.inr hu)⟩,
    fun h u hu => hu.elim (h.1 u) (h.2 u)⟩

/-- Matching on an indexed union of windows is equivalent to matching on every component. -/
@[simp] theorem matches_iUnion {ι : Sort*} {W : ι → Set Ω} {g : Perm Ω} {x y : Ω → α} :
    Matches (⋃ i, W i) g x y ↔ ∀ i, Matches (W i) g x y := by
  simp only [Matches, Set.mem_iUnion]
  exact ⟨fun h i u hu => h u ⟨i, hu⟩, fun h u ⟨i, hu⟩ => h i u hu⟩

/-- Matching by `1` on `W` is pointwise equality on `W`. -/
theorem matches_one_iff {W : Set Ω} {x y : Ω → α} :
    Matches W 1 x y ↔ ∀ u ∈ W, x u = y u :=
  Iff.rfl

/-- Moving a left factor of the permutation onto the target string (pointwise normalization). -/
theorem matches_mul_iff {W : Set Ω} {σ g : Perm Ω} {x y : Ω → α} :
    Matches W (σ * g) x y ↔ Matches W g x (fun u => y (σ u)) :=
  Iff.rfl

/-- Composition of windowed matches along `g '' W`. -/
theorem Matches.mul {W : Set Ω} {g h : Perm Ω} {x y z : Ω → α} (hg : Matches W g x y)
    (hh : Matches (g '' W) h y z) : Matches W (h * g) x z :=
  fun u hu => (hg u hu).trans (hh (g u) ⟨u, hu, rfl⟩)

/-- Reversing a match: `g⁻¹` carries `y` back to `x` on `g '' W`. -/
theorem Matches.inv {W : Set Ω} {g : Perm Ω} {x y : Ω → α} (hg : Matches W g x y) :
    Matches (g '' W) g⁻¹ y x := by
  rintro _ ⟨u, hu, rfl⟩
  rw [show g⁻¹ (g u) = u from Equiv.symm_apply_apply g u]
  exact (hg u hu).symm

/-- On the full domain `Set.univ`, `Matches` is equivalent to `relabel g x = y`. -/
theorem matches_univ_iff {g : Perm Ω} {x y : Ω → α} :
    Matches Set.univ g x y ↔ relabel g x = y := by
  constructor
  · intro h
    funext u
    have hu := h (g⁻¹ u) trivial
    rw [show g (g⁻¹ u) = u from Equiv.apply_symm_apply g u] at hu
    exact hu
  · rintro rfl u _
    exact (relabel_apply_self g x u).symm

/-- Bridge to Mathlib's `Equiv.Perm.arrowAction` on `Set.univ`. -/
theorem matches_univ_iff_smul {g : Perm Ω} {x y : Ω → α} :
    letI : MulAction (Perm Ω) (Ω → α) := arrowAction
    Matches Set.univ g x y ↔ g • x = y :=
  matches_univ_iff

end Action

/-! ### 2. Left coset covers and subgroup reconstruction -/

section Coset

variable {M : Type*} [Group M]

/-- The family `r : ι → M` lies in `G` and its left cosets of `K` cover `G`. -/
structure IsLeftCover {ι : Type*} (G K : Subgroup M) (r : ι → M) : Prop where
  /-- Every representative lies in `G`. -/
  mem : ∀ i, r i ∈ G
  /-- Every element of `G` belongs to some coset `r i • K`. -/
  cover : ∀ g ∈ G, ∃ i, (r i)⁻¹ * g ∈ K

/-- A left transversal of `K` in `G`: a left cover whose cosets are pairwise distinct. -/
structure IsLeftTransversal {ι : Type*} (G K : Subgroup M) (r : ι → M) : Prop
    extends IsLeftCover G K r where
  /-- Representatives with different indices define distinct left cosets of `K`. -/
  distinct : ∀ i j, (r i)⁻¹ * r j ∈ K → i = j

variable {ι : Type*}

/-- Distinct representatives of a left transversal define disjoint left cosets of `K`. -/
theorem IsLeftTransversal.disjoint {G K : Subgroup M} {r : ι → M}
    (hr : IsLeftTransversal G K r) {i j : ι} (hij : i ≠ j) :
    Disjoint (r i • (K : Set M)) (r j • (K : Set M)) := by
  rw [Set.disjoint_left]
  intro g hi hj
  rw [mem_leftCoset_iff, SetLike.mem_coe] at hi hj
  have hmul : (r i)⁻¹ * r j = ((r i)⁻¹ * g) * ((r j)⁻¹ * g)⁻¹ := by group
  exact hij (hr.distinct i j (hmul ▸ K.mul_mem hi (K.inv_mem hj)))

/-- Every element of `G` lies in the left coset `r i • K` for a unique index `i`. -/
theorem IsLeftTransversal.existsUnique_mem {G K : Subgroup M} {r : ι → M}
    (hr : IsLeftTransversal G K r) {g : M} (hg : g ∈ G) :
    ∃! i, g ∈ r i • (K : Set M) := by
  obtain ⟨i, hi⟩ := hr.cover g hg
  refine ⟨i, (mem_leftCoset_iff (r i)).2 hi, fun j hj => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (hr.disjoint hne) hj ((mem_leftCoset_iff (r i)).2 hi)

/-- A left cover of `G` by `K ≤ G` expresses `G` as the union of its cosets `r i • K`. -/
theorem IsLeftCover.coe_eq_iUnion {G K : Subgroup M} {r : ι → M} (hr : IsLeftCover G K r)
    (hK : K ≤ G) : (G : Set M) = ⋃ i, r i • (K : Set M) := by
  ext g
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · intro hg
    obtain ⟨i, hi⟩ := hr.cover g hg
    exact ⟨i, (mem_leftCoset_iff (r i)).2 hi⟩
  · rintro ⟨i, hi⟩
    rw [mem_leftCoset_iff] at hi
    have hmul : g = r i * ((r i)⁻¹ * g) := by group
    rw [hmul]
    exact G.mul_mem (hr.mem i) (hK hi)

/-- Branching decomposition of an arbitrary left coset `σ • G` along a cover of `G` by `K ≤ G`. -/
theorem IsLeftCover.leftCoset_eq_iUnion {G K : Subgroup M} {r : ι → M}
    (hr : IsLeftCover G K r) (hK : K ≤ G) (σ : M) :
    σ • (G : Set M) = ⋃ i, (σ * r i) • (K : Set M) := by
  rw [hr.coe_eq_iUnion hK, Set.smul_set_iUnion]
  simp only [mul_smul]

/-- **Subgroup reconstruction.** If a single left coset `a • A` equals a union of left cosets
`⋃ i, τ i • H i`, then for any index `i₀`, `A` is generated by the subgroups `H i` together with
the representative differences `(τ i₀)⁻¹ * τ i`. -/
theorem eq_closure_of_leftCoset_eq_iUnion {A : Subgroup M} {a : M} {τ : ι → M}
    {H : ι → Subgroup M} (hS : a • (A : Set M) = ⋃ i, τ i • (H i : Set M)) (i₀ : ι) :
    A = Subgroup.closure ((⋃ i, (H i : Set M)) ∪ Set.range fun i => (τ i₀)⁻¹ * τ i) := by
  have hτ : ∀ i, τ i ∈ a • (A : Set M) := fun i => by
    rw [hS]
    exact Set.mem_iUnion.2 ⟨i, mem_own_leftCoset (H i).toSubmonoid (τ i)⟩
  have hH : ∀ i, ∀ h ∈ H i, τ i * h ∈ a • (A : Set M) := fun i h hh => by
    rw [hS]
    exact Set.mem_iUnion.2 ⟨i, mem_leftCoset (τ i) hh⟩
  refine le_antisymm ?_ ?_
  · intro g hg
    have hg' : τ i₀ * g ∈ a • (A : Set M) := by
      rw [(leftCoset_eq_iff A).2 ((mem_leftCoset_iff a).1 (hτ i₀))]
      exact mem_leftCoset (τ i₀) hg
    rw [hS] at hg'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hg'
    rw [mem_leftCoset_iff] at hi
    have hsplit : g = ((τ i₀)⁻¹ * τ i) * ((τ i)⁻¹ * (τ i₀ * g)) := by group
    rw [hsplit]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))
      (Subgroup.subset_closure (Or.inl (Set.mem_iUnion.2 ⟨i, hi⟩)))
  · rw [Subgroup.closure_le]
    rintro g (hg | ⟨i, rfl⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hg
      have h1 : a⁻¹ * τ i ∈ A := (mem_leftCoset_iff a).1 (hτ i)
      have h2 : a⁻¹ * (τ i * g) ∈ A := (mem_leftCoset_iff a).1 (hH i g hi)
      have hmul : g = (a⁻¹ * τ i)⁻¹ * (a⁻¹ * (τ i * g)) := by group
      rw [SetLike.mem_coe, hmul]
      exact A.mul_mem (A.inv_mem h1) h2
    · have h0 : a⁻¹ * τ i₀ ∈ A := (mem_leftCoset_iff a).1 (hτ i₀)
      have h1 : a⁻¹ * τ i ∈ A := (mem_leftCoset_iff a).1 (hτ i)
      have hmul : (τ i₀)⁻¹ * τ i = (a⁻¹ * τ i₀)⁻¹ * (a⁻¹ * τ i) := by group
      change (τ i₀)⁻¹ * τ i ∈ A
      rw [hmul]
      exact A.mul_mem (A.inv_mem h0) h1

/-- Coset form of `eq_closure_of_leftCoset_eq_iUnion`: the union equals the coset through `τ i₀`
of the reconstructed subgroup. -/
theorem leftCoset_eq_smul_closure_of_eq_iUnion {A : Subgroup M} {a : M} {τ : ι → M}
    {H : ι → Subgroup M} (hS : a • (A : Set M) = ⋃ i, τ i • (H i : Set M)) (i₀ : ι) :
    a • (A : Set M) = τ i₀ •
      (Subgroup.closure ((⋃ i, (H i : Set M)) ∪ Set.range fun i => (τ i₀)⁻¹ * τ i) : Set M) := by
  rw [← eq_closure_of_leftCoset_eq_iUnion hS i₀]
  refine (leftCoset_eq_iff A).2 ((mem_leftCoset_iff a).1 ?_)
  rw [hS]
  exact Set.mem_iUnion.2 ⟨i₀, mem_own_leftCoset (H i₀).toSubmonoid (τ i₀)⟩

end Coset

/-! ### 3. Invariant windows, pointwise stabilizers, and orbits -/

section Window

variable {Ω : Type*}

/-- The window `W` is setwise invariant under the subgroup `G`: every `g ∈ G` maps `W` into `W`. -/
def IsInvariant (G : Subgroup (Perm Ω)) (W : Set Ω) : Prop :=
  ∀ g ∈ G, ∀ u ∈ W, g u ∈ W

/-- Pointwise characterization of `IsInvariant G W`. -/
theorem isInvariant_iff {G : Subgroup (Perm Ω)} {W : Set Ω} :
    IsInvariant G W ↔ ∀ g ∈ G, ∀ u ∈ W, g u ∈ W := by
  rfl

/-- The subgroup `G` fixes every point of `W` pointwise. -/
def FixesPointwise (G : Subgroup (Perm Ω)) (W : Set Ω) : Prop :=
  ∀ g ∈ G, ∀ u ∈ W, g u = u

/-- Pointwise characterization of `FixesPointwise G W`. -/
theorem fixesPointwise_iff {G : Subgroup (Perm Ω)} {W : Set Ω} :
    FixesPointwise G W ↔ ∀ g ∈ G, ∀ u ∈ W, g u = u := by
  rfl

/-- The pointwise stabilizer `{g ∈ G | ∀ u ∈ W, g u = u}` inside `G`. -/
def pointwiseStab (G : Subgroup (Perm Ω)) (W : Set Ω) : Subgroup (Perm Ω) :=
  G ⊓ fixingSubgroup (Perm Ω) W

/-- Membership characterization for `pointwiseStab G W`. -/
@[simp] theorem mem_pointwiseStab {G : Subgroup (Perm Ω)} {W : Set Ω} {g : Perm Ω} :
    g ∈ pointwiseStab G W ↔ g ∈ G ∧ ∀ u ∈ W, g u = u := by
  simp only [pointwiseStab, Subgroup.mem_inf, mem_fixingSubgroup_iff, Perm.smul_def]

/-- `pointwiseStab G W` is a subgroup of `G`. -/
theorem pointwiseStab_le (G : Subgroup (Perm Ω)) (W : Set Ω) : pointwiseStab G W ≤ G :=
  inf_le_left

scoped grind_pattern pointwiseStab_le => pointwiseStab G W

namespace IsInvariant

variable {G H : Subgroup (Perm Ω)} {W V : Set Ω} {g : Perm Ω} {u : Ω}

/-- Forward invariance on an element `g ∈ G` and point `u ∈ W`. -/
theorem apply_mem (hW : IsInvariant G W) (hg : g ∈ G) (hu : u ∈ W) : g u ∈ W :=
  hW g hg u hu

/-- Inverse invariance on `g ∈ G` and `u ∈ W`. -/
theorem inv_apply_mem (hW : IsInvariant G W) (hg : g ∈ G) (hu : u ∈ W) : g⁻¹ u ∈ W :=
  hW g⁻¹ (G.inv_mem hg) u hu

/-- Membership equivalence `g u ∈ W ↔ u ∈ W` for `g ∈ G` when `W` is `G`-invariant. -/
theorem apply_mem_iff (hW : IsInvariant G W) (hg : g ∈ G) : g u ∈ W ↔ u ∈ W :=
  ⟨fun h => by
    have hinv := hW.inv_apply_mem hg h
    rwa [show g⁻¹ (g u) = u from Equiv.symm_apply_apply g u] at hinv,
    hW.apply_mem hg⟩

/-- Every `g ∈ G` maps a `G`-invariant window `W` onto `W`. -/
theorem image_eq (hW : IsInvariant G W) (hg : g ∈ G) : g '' W = W := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hW.apply_mem hg hu
  · intro hv
    exact ⟨g⁻¹ v, hW.inv_apply_mem hg hv, Equiv.apply_symm_apply g v⟩

/-- Invariance is antitone in the subgroup. -/
theorem mono (hW : IsInvariant G W) (hHG : H ≤ G) : IsInvariant H W :=
  fun g hg u hu => hW g (hHG hg) u hu

/-- Unions of `G`-invariant windows are `G`-invariant. -/
theorem union (hW : IsInvariant G W) (hV : IsInvariant G V) : IsInvariant G (W ∪ V) := by
  rintro g hg u (hu | hu)
  · exact Or.inl (hW.apply_mem hg hu)
  · exact Or.inr (hV.apply_mem hg hu)

/-- Intersections of `G`-invariant windows are `G`-invariant. -/
theorem inter (hW : IsInvariant G W) (hV : IsInvariant G V) : IsInvariant G (W ∩ V) :=
  fun _ hg _ hu => ⟨hW.apply_mem hg hu.1, hV.apply_mem hg hu.2⟩

/-- Complements of `G`-invariant windows are `G`-invariant. -/
theorem compl (hW : IsInvariant G W) : IsInvariant G Wᶜ :=
  fun _ hg _ hu h => hu ((hW.apply_mem_iff hg).1 h)

/-- Set differences of `G`-invariant windows are `G`-invariant. -/
theorem diff (hW : IsInvariant G W) (hV : IsInvariant G V) : IsInvariant G (W \ V) :=
  hW.inter hV.compl

end IsInvariant

/-- The empty window is invariant under every subgroup. -/
@[simp] theorem isInvariant_empty (G : Subgroup (Perm Ω)) : IsInvariant G ∅ :=
  fun _ _ _ hu => hu.elim

/-- The full domain `Set.univ` is invariant under every subgroup. -/
@[simp] theorem isInvariant_univ (G : Subgroup (Perm Ω)) : IsInvariant G Set.univ :=
  fun _ _ _ _ => trivial

/-- Every window is invariant under the trivial subgroup `⊥`. -/
@[simp] theorem isInvariant_bot (W : Set Ω) : IsInvariant ⊥ W := by
  intro g hg u hu
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact hu

/-- Indexed unions of `G`-invariant windows are `G`-invariant. -/
theorem isInvariant_iUnion {ι : Sort*} {G : Subgroup (Perm Ω)} {W : ι → Set Ω}
    (hW : ∀ i, IsInvariant G (W i)) : IsInvariant G (⋃ i, W i) := by
  intro g hg u hu
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu
  exact Set.mem_iUnion.2 ⟨i, (hW i).apply_mem hg hi⟩

/-- `IsInvariant G W` is equivalent to containment in the setwise stabilizer of `W`. -/
theorem isInvariant_iff_le_stabilizer {G : Subgroup (Perm Ω)} {W : Set Ω} :
    IsInvariant G W ↔ G ≤ MulAction.stabilizer (Perm Ω) W := by
  constructor
  · intro hW g hg
    rw [MulAction.mem_stabilizer_iff, ← Set.image_smul]
    exact hW.image_eq hg
  · intro hG g hg u hu
    have h : g • W = W := hG hg
    rw [← Set.image_smul] at h
    exact h ▸ ⟨u, hu, rfl⟩

/-- A permutation mapping a finite set into itself maps it onto itself. -/
theorem image_eq_of_mapsTo_of_finite {W : Set Ω} (hW : W.Finite) {g : Perm Ω}
    (hg : ∀ u ∈ W, g u ∈ W) : g '' W = W := by
  have hsub : g '' W ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩
    exact hg u hu
  refine Set.eq_of_subset_of_ncard_le hsub ?_ hW
  rw [Set.ncard_image_of_injective W g.injective]

/-- For a finite window, invariance under a generated subgroup reduces to forward invariance under
its generators. -/
theorem isInvariant_closure_iff {S : Set (Perm Ω)} {W : Set Ω} (hW : W.Finite) :
    IsInvariant (Subgroup.closure S) W ↔ ∀ g ∈ S, ∀ u ∈ W, g u ∈ W := by
  refine ⟨fun h g hg => h g (Subgroup.subset_closure hg), fun h => ?_⟩
  rw [isInvariant_iff_le_stabilizer, Subgroup.closure_le]
  intro g hg
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← Set.image_smul]
  exact image_eq_of_mapsTo_of_finite hW (h g hg)

/-- A subgroup fixing `W` pointwise leaves `W` invariant. -/
theorem isInvariant_of_fixesPointwise {G : Subgroup (Perm Ω)} {W : Set Ω}
    (h : FixesPointwise G W) : IsInvariant G W := by
  intro g hg u hu
  rw [h g hg u hu]
  exact hu

/-- `FixesPointwise` is antitone in both subgroup and window. -/
theorem FixesPointwise.mono {G H : Subgroup (Perm Ω)} {W V : Set Ω} (h : FixesPointwise G W)
    (hHG : H ≤ G) (hVW : V ⊆ W) : FixesPointwise H V :=
  fun g hg u hu => h g (hHG hg) u (hVW hu)

/-- Every subgroup fixes the empty window pointwise. -/
@[simp] theorem fixesPointwise_empty (G : Subgroup (Perm Ω)) : FixesPointwise G ∅ :=
  fun _ _ _ hu => hu.elim

/-- The trivial subgroup fixes every window pointwise. -/
@[simp] theorem fixesPointwise_bot (W : Set Ω) : FixesPointwise ⊥ W := by
  intro g hg u _
  rw [Subgroup.mem_bot] at hg
  subst hg
  rfl

/-- Pointwise fixing by a generated subgroup reduces to checking the generators. -/
theorem fixesPointwise_closure_iff {S : Set (Perm Ω)} {W : Set Ω} :
    FixesPointwise (Subgroup.closure S) W ↔ ∀ g ∈ S, ∀ u ∈ W, g u = u := by
  refine ⟨fun h g hg => h g (Subgroup.subset_closure hg), fun h g hg => ?_⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact fun _ _ => rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro u hu
    rw [Perm.mul_apply, ih₂ u hu, ih₁ u hu]
  | inv g _ ih =>
    intro u hu
    conv_lhs => rw [← ih u hu]
    exact Equiv.symm_apply_apply g u

/-- Every `G`-orbit `MulAction.orbit G u` is `G`-invariant. -/
theorem isInvariant_orbit (G : Subgroup (Perm Ω)) (u : Ω) :
    IsInvariant G (MulAction.orbit G u) := by
  intro g hg v hv
  obtain ⟨⟨h, hh⟩, rfl⟩ := MulAction.mem_orbit_iff.1 hv
  exact MulAction.mem_orbit_iff.2 ⟨⟨g * h, G.mul_mem hg hh⟩, rfl⟩

/-- Any `G`-invariant window containing `u` contains the entire orbit `MulAction.orbit G u`. -/
theorem orbit_subset_of_isInvariant {G : Subgroup (Perm Ω)} {W : Set Ω} (hW : IsInvariant G W)
    {u : Ω} (hu : u ∈ W) : MulAction.orbit G u ⊆ W := by
  intro v hv
  obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.mem_orbit_iff.1 hv
  exact hW.apply_mem hg hu

/-- `G` acts transitively on the window `W`. -/
def IsTransitiveOn (G : Subgroup (Perm Ω)) (W : Set Ω) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, ∃ g ∈ G, g u = v

/-- Pointwise characterization of `IsTransitiveOn G W`. -/
theorem isTransitiveOn_iff {G : Subgroup (Perm Ω)} {W : Set Ω} :
    IsTransitiveOn G W ↔ ∀ u ∈ W, ∀ v ∈ W, ∃ g ∈ G, g u = v := by
  rfl

/-- On a `G`-invariant window on which `G` acts transitively, the orbit of any point `u ∈ W` is
the whole window `W`. -/
theorem IsTransitiveOn.orbit_eq {G : Subgroup (Perm Ω)} {W : Set Ω} (hW : IsInvariant G W)
    (hT : IsTransitiveOn G W) {u : Ω} (hu : u ∈ W) : MulAction.orbit G u = W :=
  Set.Subset.antisymm (orbit_subset_of_isInvariant hW hu) fun v hv => by
    obtain ⟨g, hg, rfl⟩ := hT u hu v hv
    exact MulAction.mem_orbit_iff.2 ⟨⟨g, hg⟩, rfl⟩

end Window

/-! ### 4. Windowed string isomorphism and automorphism subgroup -/

section Iso

variable {Ω α : Type*} {W W₁ W₂ : Set Ω} {σ τ g : Perm Ω} {G H K : Subgroup (Perm Ω)}
  {x y : Ω → α}

/-- The windowed isomorphisms from `x` to `y` inside the left coset `σ • G`:
`{g ∈ σ • G | ∀ u ∈ W, x u = y (g u)}`. -/
def iso (W : Set Ω) (σ : Perm Ω) (G : Subgroup (Perm Ω)) (x y : Ω → α) : Set (Perm Ω) :=
  {g | g ∈ σ • (G : Set (Perm Ω)) ∧ Matches W g x y}

/-- Membership characterization for `iso W σ G x y`. -/
@[simp, scoped grind =] theorem mem_iso :
    g ∈ iso W σ G x y ↔ σ⁻¹ * g ∈ G ∧ Matches W g x y := by
  rw [iso, Set.mem_ofPred_eq, mem_leftCoset_iff, SetLike.mem_coe]

/-- Every solution in `iso W σ G x y` belongs to the ambient left coset `σ • G`. -/
theorem iso_subset_leftCoset : iso W σ G x y ⊆ σ • (G : Set (Perm Ω)) :=
  fun _ hg => hg.1

/-- `iso` is antitone in the window. -/
theorem iso_anti_window (hWV : W₁ ⊆ W₂) : iso W₂ σ G x y ⊆ iso W₁ σ G x y :=
  fun _ hg => ⟨hg.1, hg.2.mono hWV⟩

/-- `iso` is monotone in the ambient left coset. -/
theorem iso_mono_group (hHG : H ≤ G) (hτ : σ⁻¹ * τ ∈ G) :
    iso W τ H x y ⊆ iso W σ G x y := by
  intro g hg
  rw [mem_iso] at hg ⊢
  have hmul : σ⁻¹ * g = (σ⁻¹ * τ) * (τ⁻¹ * g) := by group
  exact ⟨hmul ▸ G.mul_mem hτ (hHG hg.1), hg.2⟩

/-- Replacing `σ` by another representative of the same left coset leaves `iso` unchanged. -/
theorem iso_congr_leftCoset {σ' : Perm Ω}
    (h : σ • (G : Set (Perm Ω)) = σ' • (G : Set (Perm Ω))) :
    iso W σ G x y = iso W σ' G x y := by
  ext h'
  simp only [iso, Set.mem_ofPred_eq, h]

/-- On the empty window, every element of `σ • G` is a solution. -/
@[simp, scoped grind =] theorem iso_empty_window :
    iso ∅ σ G x y = σ • (G : Set (Perm Ω)) := by
  ext h'
  simp only [mem_iso, matches_empty, and_true, mem_leftCoset_iff, SetLike.mem_coe]

/-- Over an empty domain, every window is empty and `iso` is the whole coset. -/
theorem iso_of_isEmpty [IsEmpty Ω] : iso W σ G x y = σ • (G : Set (Perm Ω)) := by
  rw [Set.eq_empty_of_isEmpty W, iso_empty_window]

/-- On `Set.univ`, solutions are elements of `σ • G` relabeling `x` to `y`. -/
theorem mem_iso_univ : g ∈ iso Set.univ σ G x y ↔ σ⁻¹ * g ∈ G ∧ relabel g x = y := by
  rw [mem_iso, matches_univ_iff]

/-- Left multiplication of the coset shift moves onto the target string. -/
theorem iso_mul_left (π : Perm Ω) :
    iso W (π * σ) G x y = π • iso W σ G x (fun u => y (π u)) := by
  ext h'
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_iso, mem_iso, mul_inv_rev, mul_assoc,
    ← matches_mul_iff, mul_inv_cancel_left]

/-- **Coset normalization.** An arbitrary coset `σ • G` reduces to the subgroup `G` itself by
replacing the target string `y` with `y ∘ σ`. -/
@[scoped grind =] theorem iso_eq_smul_iso_one (W : Set Ω) (σ : Perm Ω) (G : Subgroup (Perm Ω))
    (x y : Ω → α) :
    iso W σ G x y = σ • iso W 1 G x (fun u => y (σ u)) := by
  simpa only [mul_one] using iso_mul_left (W := W) (σ := 1) (G := G) (x := x) (y := y) σ

/-- Membership characterization for normalized `iso W 1 G x y`. -/
theorem mem_iso_one : g ∈ iso W 1 G x y ↔ g ∈ G ∧ Matches W g x y := by
  rw [mem_iso, inv_one, one_mul]

/-- Solutions on a union `W₁ ∪ W₂` are solutions on `W₁` that also match on `W₂`. -/
theorem iso_union : iso (W₁ ∪ W₂) σ G x y = iso W₁ σ G x y ∩ {h' | Matches W₂ h' x y} := by
  ext h'
  simp only [iso, Set.mem_inter_iff, Set.mem_ofPred_eq, matches_union, and_assoc]

/-- **Sequential windows.** Once `W₁` has been solved as `τ • H`, the union `W₁ ∪ W₂` is solved by
`W₂` inside the updated coset `τ • H`. -/
theorem iso_union_of_eq_smul (h : iso W₁ σ G x y = τ • (H : Set (Perm Ω))) :
    iso (W₁ ∪ W₂) σ G x y = iso W₂ τ H x y := by
  rw [iso_union, h]
  rfl

/-- If `W₁` has no solution, neither does `W₁ ∪ W₂`. -/
theorem iso_union_of_eq_empty (h : iso W₁ σ G x y = ∅) : iso (W₁ ∪ W₂) σ G x y = ∅ := by
  rw [iso_union, h, Set.empty_inter]

/-- If `G` fixes `W` pointwise, every element of `σ • G` matches iff `σ` matches. -/
theorem matches_iff_of_fixesPointwise (hG : FixesPointwise G W) (hg : σ⁻¹ * g ∈ G) :
    Matches W g x y ↔ Matches W σ x y := by
  have hgu : ∀ u ∈ W, g u = σ u := fun u hu => by
    have hfix := hG _ hg u hu
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq] at hfix
    exact hfix
  simp only [Matches]
  exact ⟨fun h u hu => hgu u hu ▸ h u hu, fun h u hu => (hgu u hu).symm ▸ h u hu⟩

/-- If `G` fixes `W` pointwise and `σ` matches, the solution set is the full coset `σ • G`. -/
theorem iso_of_fixesPointwise_of_matches (hG : FixesPointwise G W) (hm : Matches W σ x y) :
    iso W σ G x y = σ • (G : Set (Perm Ω)) := by
  ext h'
  rw [mem_iso, mem_leftCoset_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, (matches_iff_of_fixesPointwise hG h).2 hm⟩⟩

/-- If `G` fixes `W` pointwise and `σ` does not match, the solution set is empty. -/
theorem iso_of_fixesPointwise_of_not_matches (hG : FixesPointwise G W)
    (hm : ¬ Matches W σ x y) : iso W σ G x y = ∅ := by
  ext h'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  rw [mem_iso] at h
  exact hm ((matches_iff_of_fixesPointwise hG h.1).1 h.2)

/-- **Subgroup branching.** Along a left cover `r` of `G` by `K ≤ G`, `iso W σ G x y` splits as
the union of `iso W (σ * r i) K x y`. -/
theorem iso_eq_iUnion_of_isLeftCover {ι : Type*} {r : ι → Perm Ω} (hr : IsLeftCover G K r)
    (hK : K ≤ G) : iso W σ G x y = ⋃ i, iso W (σ * r i) K x y := by
  ext h'
  simp only [iso, Set.mem_iUnion, Set.mem_ofPred_eq, hr.leftCoset_eq_iUnion hK σ]
  exact ⟨fun ⟨⟨i, hi⟩, hm⟩ => ⟨i, hi, hm⟩, fun ⟨i, hi, hm⟩ => ⟨⟨i, hi⟩, hm⟩⟩

end Iso

section Aut

variable {Ω α : Type*} {W W₁ W₂ : Set Ω} {σ τ g h : Perm Ω} {G H : Subgroup (Perm Ω)}
  {x y : Ω → α}

/-- The automorphism subgroup of `x` on the `G`-invariant window `W`: elements of `G` preserving
`x` at every position in `W`. -/
def aut (hW : IsInvariant G W) (x : Ω → α) : Subgroup (Perm Ω) where
  carrier := {k | k ∈ G ∧ Matches W k x x}
  one_mem' := ⟨G.one_mem, matches_self_one W x⟩
  mul_mem' := by
    rintro k₁ k₂ ⟨hk₁, hm₁⟩ ⟨hk₂, hm₂⟩
    refine ⟨G.mul_mem hk₁ hk₂, fun u hu => ?_⟩
    rw [Perm.mul_apply]
    exact (hm₂ u hu).trans (hm₁ _ (hW.apply_mem hk₂ hu))
  inv_mem' := by
    rintro k ⟨hk, hm⟩
    refine ⟨G.inv_mem hk, fun u hu => ?_⟩
    have hinv := hm _ (hW.inv_apply_mem hk hu)
    rw [show k (k⁻¹ u) = u from Equiv.apply_symm_apply k u] at hinv
    exact hinv.symm

/-- Membership characterization for `aut hW x`. -/
@[simp, scoped grind =] theorem mem_aut (hW : IsInvariant G W) :
    h ∈ aut hW x ↔ h ∈ G ∧ Matches W h x x :=
  Iff.rfl

/-- `aut hW x` is a subgroup of `G`. -/
theorem aut_le (hW : IsInvariant G W) (x : Ω → α) : aut hW x ≤ G :=
  fun _ hk => hk.1

scoped grind_pattern aut_le => aut hW x

/-- As a set, `aut hW x` equals `iso W 1 G x x`. -/
@[scoped grind =] theorem coe_aut (hW : IsInvariant G W) (x : Ω → α) :
    (aut hW x : Set (Perm Ω)) = iso W 1 G x x := by
  ext k
  rw [mem_iso_one]
  rfl

/-- Any `G`-invariant window remains invariant under `aut hW x`. -/
theorem IsInvariant.aut {V : Set Ω} (hV : IsInvariant G V) (hW : IsInvariant G W)
    (x : Ω → α) : IsInvariant (aut hW x) V :=
  hV.mono (aut_le hW x)

/-- On the empty window, the automorphism subgroup is the whole group `G`. -/
@[simp] theorem aut_empty_window (x : Ω → α) : aut (isInvariant_empty G) x = G := by
  ext k
  simp only [mem_aut, matches_empty, and_true]

/-- When `G` fixes `W` pointwise, `aut` is the whole group `G`. -/
theorem aut_of_fixesPointwise (hG : FixesPointwise G W) (x : Ω → α) :
    aut (isInvariant_of_fixesPointwise hG) x = G := by
  ext k
  rw [mem_aut]
  exact ⟨fun hk => hk.1, fun hk => ⟨hk, fun u hu => by rw [hG k hk u hu]⟩⟩

/-- **Solution-coset theorem.** If `W` is `G`-invariant and `τ ∈ iso W σ G x y`, then the full
solution set is the left coset `τ • aut hW x`. -/
theorem iso_eq_smul_aut (hW : IsInvariant G W) (hτ : τ ∈ iso W σ G x y) :
    iso W σ G x y = τ • (aut hW x : Set (Perm Ω)) := by
  rw [mem_iso] at hτ
  obtain ⟨hστ, hτm⟩ := hτ
  ext k
  rw [mem_iso, mem_leftCoset_iff, SetLike.mem_coe, mem_aut]
  constructor
  · rintro ⟨hσk, hkm⟩
    have hG : τ⁻¹ * k ∈ G := by
      have hmul : τ⁻¹ * k = (σ⁻¹ * τ)⁻¹ * (σ⁻¹ * k) := by group
      rw [hmul]
      exact G.mul_mem (G.inv_mem hστ) hσk
    refine ⟨hG, fun u hu => ?_⟩
    have hv := hτm _ (hW.apply_mem hG hu)
    rw [Perm.mul_apply, show τ (τ⁻¹ (k u)) = k u from Equiv.apply_symm_apply τ (k u)] at hv
    exact (hkm u hu).trans hv.symm
  · rintro ⟨hG, hm⟩
    refine ⟨?_, fun u hu => ?_⟩
    · have hmul : σ⁻¹ * k = (σ⁻¹ * τ) * (τ⁻¹ * k) := by group
      rw [hmul]
      exact G.mul_mem hστ hG
    · have hv := hτm _ (hW.apply_mem hG hu)
      rw [Perm.mul_apply, show τ (τ⁻¹ (k u)) = k u from Equiv.apply_symm_apply τ (k u)] at hv
      exact (hm u hu).trans hv

/-- Every solution set on a `G`-invariant window is either empty or a single left coset of
`aut hW x`. -/
theorem iso_eq_empty_or_eq_smul_aut (hW : IsInvariant G W) :
    iso W σ G x y = ∅ ∨ ∃ τ ∈ iso W σ G x y, iso W σ G x y = τ • (aut hW x : Set (Perm Ω)) := by
  rcases (iso W σ G x y).eq_empty_or_nonempty with h | ⟨τ, hτ⟩
  · exact Or.inl h
  · exact Or.inr ⟨τ, hτ, iso_eq_smul_aut hW hτ⟩

/-- A nonempty solution coset uniquely determines its subgroup as `aut hW x`. -/
theorem eq_aut_of_iso_eq_smul (hW : IsInvariant G W)
    (heq : iso W σ G x y = τ • (H : Set (Perm Ω))) : H = aut hW x := by
  have hτ : τ ∈ iso W σ G x y := heq ▸ mem_own_leftCoset H.toSubmonoid τ
  have h' : τ • (H : Set (Perm Ω)) = τ • (aut hW x : Set (Perm Ω)) :=
    heq.symm.trans (iso_eq_smul_aut hW hτ)
  ext k
  have hmem := congrArg (fun S : Set (Perm Ω) => τ * k ∈ S) h'
  simp only [mem_leftCoset_iff, inv_mul_cancel_left, eq_iff_iff] at hmem
  exact hmem

/-- **Sequential windows, coset form.** After solving `W₁` with witness `τ`, `W₁ ∪ W₂` reduces to
`W₂` inside `τ • aut hW₁ x`. -/
theorem iso_union_eq_iso_aut (hW₁ : IsInvariant G W₁) (hτ : τ ∈ iso W₁ σ G x y) :
    iso (W₁ ∪ W₂) σ G x y = iso W₂ τ (aut hW₁ x) x y :=
  iso_union_of_eq_smul (iso_eq_smul_aut hW₁ hτ)

/-- **Branch reconstruction.** If `iso W σ G x y` equals a union of branch cosets
`⋃ i, τ i • H i`, then `aut hW x` is generated by the `H i` and the differences `(τ i₀)⁻¹ * τ i`. -/
theorem aut_eq_closure_of_iso_eq_iUnion (hW : IsInvariant G W) {ι : Type*} {τ : ι → Perm Ω}
    {H : ι → Subgroup (Perm Ω)} (hS : iso W σ G x y = ⋃ i, τ i • (H i : Set (Perm Ω)))
    (i₀ : ι) :
    aut hW x = Subgroup.closure ((⋃ i, (H i : Set (Perm Ω))) ∪
      Set.range fun i => (τ i₀)⁻¹ * τ i) := by
  have hτ : τ i₀ ∈ iso W σ G x y := by
    rw [hS]
    exact Set.mem_iUnion.2 ⟨i₀, mem_own_leftCoset (H i₀).toSubmonoid (τ i₀)⟩
  rw [iso_eq_smul_aut hW hτ] at hS
  exact eq_closure_of_leftCoset_eq_iUnion hS i₀

/-- Coset form of `aut_eq_closure_of_iso_eq_iUnion`. -/
theorem iso_eq_smul_closure_of_iso_eq_iUnion (hW : IsInvariant G W) {ι : Type*}
    {τ : ι → Perm Ω} {H : ι → Subgroup (Perm Ω)}
    (hS : iso W σ G x y = ⋃ i, τ i • (H i : Set (Perm Ω))) (i₀ : ι) :
    iso W σ G x y = τ i₀ • (Subgroup.closure ((⋃ i, (H i : Set (Perm Ω))) ∪
      Set.range fun i => (τ i₀)⁻¹ * τ i) : Set (Perm Ω)) := by
  have hτ : τ i₀ ∈ iso W σ G x y := by
    rw [hS]
    exact Set.mem_iUnion.2 ⟨i₀, mem_own_leftCoset (H i₀).toSubmonoid (τ i₀)⟩
  rw [← aut_eq_closure_of_iso_eq_iUnion hW hS i₀]
  exact iso_eq_smul_aut hW hτ

end Aut

/-! ### 5. Structured semantic answers -/

/-- A nonempty left coset `rep • group` of permutations of `Ω`. -/
@[ext] structure PermCoset (Ω : Type*) where
  /-- Coset representative `τ : Equiv.Perm Ω`. -/
  rep : Perm Ω
  /-- Underlying subgroup `H ≤ Equiv.Perm Ω`. -/
  group : Subgroup (Perm Ω)

/-- The set of permutations `c.rep • c.group` denoted by a `PermCoset`. -/
@[expose] def PermCoset.denote {Ω : Type*} (c : PermCoset Ω) : Set (Perm Ω) :=
  c.rep • (c.group : Set (Perm Ω))

/-- Membership characterization for `PermCoset.denote`. -/
@[simp, scoped grind =] theorem PermCoset.mem_denote {Ω : Type*} (c : PermCoset Ω) (g : Perm Ω) :
    g ∈ c.denote ↔ c.rep⁻¹ * g ∈ c.group :=
  mem_leftCoset_iff c.rep

/-- The representative `c.rep` belongs to `c.denote`. -/
theorem PermCoset.rep_mem_denote {Ω : Type*} (c : PermCoset Ω) : c.rep ∈ c.denote :=
  mem_own_leftCoset c.group.toSubmonoid c.rep

scoped grind_pattern PermCoset.rep_mem_denote => c.denote

/-- Semantic result of a String Isomorphism solver: either empty (`coset = none`) or a single
left coset `rep • group` (`coset = some c`). -/
@[ext] structure IsoAnswer (Ω : Type*) where
  /-- Optional nonempty left coset of solutions (`none` denotes `∅`). -/
  coset : Option (PermCoset Ω)

namespace IsoAnswer

variable {Ω α : Type*}

/-- The empty semantic answer (no isomorphism exists). -/
def empty : IsoAnswer Ω := ⟨none⟩

/-- The nonempty semantic answer denoting the left coset `τ • H`. -/
def ofCoset (τ : Perm Ω) (H : Subgroup (Perm Ω)) : IsoAnswer Ω := ⟨some ⟨τ, H⟩⟩

/-- The set of permutations denoted by an `IsoAnswer`. -/
def denote (a : IsoAnswer Ω) : Set (Perm Ω) :=
  match a.coset with
  | none => ∅
  | some c => c.denote

/-- `IsoAnswer.empty` denotes `∅`. -/
@[simp, scoped grind =] theorem denote_empty : (empty : IsoAnswer Ω).denote = ∅ := by
  rfl

/-- `IsoAnswer.ofCoset τ H` denotes `τ • H`. -/
@[simp, scoped grind =] theorem denote_ofCoset (τ : Perm Ω) (H : Subgroup (Perm Ω)) :
    (ofCoset τ H).denote = τ • (H : Set (Perm Ω)) := by
  rfl

/-- Unfolding `IsoAnswer.denote` on `⟨none⟩`. -/
@[simp, scoped grind =] theorem denote_mk_none : (⟨none⟩ : IsoAnswer Ω).denote = ∅ := by
  rfl

/-- Unfolding `IsoAnswer.denote` on `⟨some c⟩`. -/
@[simp, scoped grind =] theorem denote_mk_some (c : PermCoset Ω) :
    (⟨some c⟩ : IsoAnswer Ω).denote = c.denote := by
  rfl

/-- The `coset` field of `IsoAnswer.empty` is `none`. -/
@[simp, scoped grind =] theorem coset_empty : (empty : IsoAnswer Ω).coset = none := by
  rfl

/-- The `coset` field of `IsoAnswer.ofCoset τ H` is `some ⟨τ, H⟩`. -/
@[simp, scoped grind =] theorem coset_ofCoset (τ : Perm Ω) (H : Subgroup (Perm Ω)) :
    (ofCoset τ H).coset = some ⟨τ, H⟩ := by
  rfl

/-- An `IsoAnswer` is correct when it denotes exactly `iso W σ G x y`. -/
def IsCorrect (a : IsoAnswer Ω) (W : Set Ω) (σ : Perm Ω) (G : Subgroup (Perm Ω))
    (x y : Ω → α) : Prop :=
  a.denote = iso W σ G x y

/-- Characterization of `IsoAnswer.IsCorrect`. -/
theorem isCorrect_iff {a : IsoAnswer Ω} {W : Set Ω} {σ : Perm Ω} {G : Subgroup (Perm Ω)}
    {x y : Ω → α} : a.IsCorrect W σ G x y ↔ a.denote = iso W σ G x y := by
  rfl

section Correctness

variable {W : Set Ω} {σ τ : Perm Ω} {G H : Subgroup (Perm Ω)} {x y : Ω → α} {a : IsoAnswer Ω}

/-- A correct answer equals `IsoAnswer.empty` iff the solution set is empty. -/
theorem IsCorrect.eq_empty_iff (ha : IsCorrect a W σ G x y) :
    a = empty ↔ iso W σ G x y = ∅ := by
  unfold IsCorrect at ha
  rcases a with ⟨_ | c⟩
  · simp only [empty, true_iff]
    exact ha.symm
  · constructor
    · intro h
      have h' := congrArg IsoAnswer.coset h
      simp only [coset_empty, reduceCtorEq] at h'
    · intro hempty
      have hne : c.denote.Nonempty := ⟨c.rep, c.rep_mem_denote⟩
      rw [← denote_mk_some c, ha, hempty] at hne
      exact False.elim (Set.not_nonempty_empty hne)

/-- Any subgroup returned by a correct nonempty `IsoAnswer` is contained in the ambient
group `G`. -/
theorem IsCorrect.subgroup_le (ha : IsCorrect (ofCoset τ H) W σ G x y) : H ≤ G := by
  unfold IsCorrect at ha
  rw [denote_ofCoset] at ha
  have hτ : σ⁻¹ * τ ∈ G := (mem_iso.1 (ha ▸ mem_own_leftCoset H.toSubmonoid τ)).1
  intro h hh
  have hτh : σ⁻¹ * (τ * h) ∈ G := (mem_iso.1 (ha ▸ mem_leftCoset τ hh)).1
  have hmul : h = (σ⁻¹ * τ)⁻¹ * (σ⁻¹ * (τ * h)) := by group
  rw [hmul]
  exact G.mul_mem (G.inv_mem hτ) hτh

/-- A correct nonempty answer carries a solution representative and exactly `aut hW x`. -/
theorem IsCorrect.of_ofCoset (hW : IsInvariant G W)
    (ha : IsCorrect (ofCoset τ H) W σ G x y) :
    τ ∈ iso W σ G x y ∧ H = aut hW x := by
  unfold IsCorrect at ha
  rw [denote_ofCoset] at ha
  exact ⟨ha ▸ mem_own_leftCoset H.toSubmonoid τ, eq_aut_of_iso_eq_smul hW ha.symm⟩

/-- Any solution `τ` paired with `aut hW x` is a correct answer. -/
theorem isCorrect_ofCoset_aut (hW : IsInvariant G W) (hτ : τ ∈ iso W σ G x y) :
    IsCorrect (ofCoset τ (aut hW x)) W σ G x y :=
  (iso_eq_smul_aut hW hτ).symm

/-- `IsoAnswer.empty` is correct whenever `iso W σ G x y = ∅`. -/
theorem isCorrect_empty (h : iso W σ G x y = ∅) :
    IsCorrect (empty : IsoAnswer Ω) W σ G x y :=
  h.symm

end Correctness

end IsoAnswer

/-! ### 6. Sequential window reduction -/

section Sequential

variable {Ω α : Type*}

/-- The union of a list of windows. -/
@[expose] def seqUnion : List (Set Ω) → Set Ω
  | [] => ∅
  | W :: Ws => W ∪ seqUnion Ws

/-- `seqUnion [] = ∅`. -/
@[simp, scoped grind =] theorem seqUnion_nil : seqUnion ([] : List (Set Ω)) = ∅ :=
  rfl

/-- `seqUnion (W :: Ws) = W ∪ seqUnion Ws`. -/
@[simp, scoped grind =] theorem seqUnion_cons (W : Set Ω) (Ws : List (Set Ω)) :
    seqUnion (W :: Ws) = W ∪ seqUnion Ws :=
  rfl

/-- Membership characterization for `seqUnion`. -/
@[simp] theorem mem_seqUnion {Ws : List (Set Ω)} {u : Ω} :
    u ∈ seqUnion Ws ↔ ∃ W ∈ Ws, u ∈ W := by
  induction Ws with
  | nil => simp only [seqUnion_nil, Set.mem_empty_iff_false, List.not_mem_nil, false_and,
      exists_false]
  | cons W Ws ih =>
    simp only [seqUnion_cons, Set.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- If every window in `Ws` is `G`-invariant, so is `seqUnion Ws`. -/
theorem isInvariant_seqUnion {G : Subgroup (Perm Ω)} {Ws : List (Set Ω)}
    (h : ∀ W ∈ Ws, IsInvariant G W) : IsInvariant G (seqUnion Ws) := by
  induction Ws with
  | nil => exact isInvariant_empty G
  | cons W Ws ih =>
    exact (h W List.mem_cons_self).union (ih fun V hV => h V (List.mem_cons_of_mem _ hV))

section

variable {W₁ W₂ : Set Ω} {σ τ : Perm Ω} {G H : Subgroup (Perm Ω)} {x y : Ω → α}

/-- If the first window has empty answer, so does the union. -/
theorem IsoAnswer.IsCorrect.union_empty
    (h₁ : IsoAnswer.IsCorrect (IsoAnswer.empty : IsoAnswer Ω) W₁ σ G x y) :
    IsoAnswer.IsCorrect (IsoAnswer.empty : IsoAnswer Ω) (W₁ ∪ W₂) σ G x y := by
  unfold IsoAnswer.IsCorrect at h₁ ⊢
  rw [IsoAnswer.denote_empty] at h₁ ⊢
  exact (iso_union_of_eq_empty h₁.symm).symm

/-- **Sequential window reduction.** After solving `W₁` as `ofCoset τ H`, a correct answer for
`W₂` inside `τ • H` is a correct answer for `W₁ ∪ W₂` inside `σ • G`. -/
theorem IsoAnswer.IsCorrect.union_ofCoset {a₂ : IsoAnswer Ω}
    (h₁ : IsoAnswer.IsCorrect (IsoAnswer.ofCoset τ H) W₁ σ G x y)
    (h₂ : IsoAnswer.IsCorrect a₂ W₂ τ H x y) :
    IsoAnswer.IsCorrect a₂ (W₁ ∪ W₂) σ G x y := by
  unfold IsoAnswer.IsCorrect at h₁ h₂ ⊢
  rw [IsoAnswer.denote_ofCoset] at h₁
  rw [h₂, iso_union_of_eq_smul h₁.symm]

/-- Any `G`-invariant window `V` stays invariant under the subgroup returned by a correct
nonempty answer. -/
theorem IsoAnswer.IsCorrect.isInvariant_of_ofCoset {V : Set Ω}
    (h₁ : IsoAnswer.IsCorrect (IsoAnswer.ofCoset τ H) W₁ σ G x y) (hV : IsInvariant G V) :
    IsInvariant H V :=
  hV.mono h₁.subgroup_le

end

end Sequential

/-! ### 7. Subgroup-branching answer combination -/

namespace IsoAnswer

variable {Ω α : Type*}

/-- Extract all nonempty branch cosets in order. -/
def successes (as : List (IsoAnswer Ω)) : List (PermCoset Ω) :=
  as.filterMap IsoAnswer.coset

/-- `successes [] = []`. -/
@[simp, scoped grind =] theorem successes_nil : successes ([] : List (IsoAnswer Ω)) = [] := by
  rfl

/-- An empty branch answer is skipped by `successes`. -/
@[simp, scoped grind =] theorem successes_cons_empty (as : List (IsoAnswer Ω)) :
    successes (empty :: as) = successes as := by
  rfl

/-- A nonempty branch answer is retained by `successes`. -/
@[simp, scoped grind =] theorem successes_cons_ofCoset (τ : Perm Ω) (H : Subgroup (Perm Ω))
    (as : List (IsoAnswer Ω)) :
    successes (ofCoset τ H :: as) = ⟨τ, H⟩ :: successes as := by
  rfl

/-- `successes as = []` iff every branch answer is `IsoAnswer.empty`. -/
theorem successes_eq_nil_iff {as : List (IsoAnswer Ω)} :
    successes as = [] ↔ ∀ a ∈ as, a = empty := by
  simp only [successes, List.filterMap_eq_nil_iff]
  constructor
  · intro h a ha
    exact IsoAnswer.ext (h a ha)
  · intro h a ha
    rw [h a ha, coset_empty]

/-- Subgroup reconstructed from successful branch cosets with chosen base representative `τ₀`. -/
def branchSubgroup (τ₀ : Perm Ω) (cs : List (PermCoset Ω)) : Subgroup (Perm Ω) :=
  Subgroup.closure ((⋃ c ∈ cs, (c.group : Set (Perm Ω))) ∪ {g | ∃ c ∈ cs, g = τ₀⁻¹ * c.rep})

/-- Defining closure formula for `branchSubgroup`. -/
theorem branchSubgroup_eq_closure (τ₀ : Perm Ω) (cs : List (PermCoset Ω)) :
    branchSubgroup τ₀ cs =
      Subgroup.closure ((⋃ c ∈ cs, (c.group : Set (Perm Ω))) ∪
        {g | ∃ c ∈ cs, g = τ₀⁻¹ * c.rep}) := by
  rfl

/-- `branchSubgroup τ₀ [] = ⊥`. -/
@[simp, scoped grind =] theorem branchSubgroup_nil (τ₀ : Perm Ω) :
    branchSubgroup τ₀ ([] : List (PermCoset Ω)) = ⊥ := by
  rw [branchSubgroup_eq_closure]
  have h : ((⋃ c ∈ ([] : List (PermCoset Ω)), (c.group : Set (Perm Ω))) ∪
      {g | ∃ c ∈ ([] : List (PermCoset Ω)), g = τ₀⁻¹ * c.rep}) = ∅ := by
    ext g
    simp only [Set.mem_union, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_ofPred_eq, false_and, exists_false, or_self, Set.mem_empty_iff_false]
  rw [h, Subgroup.closure_empty]

/-- A subgroup `H` contains `branchSubgroup τ₀ cs` iff it contains every branch subgroup `c.group`
and every representative difference `τ₀⁻¹ * c.rep` for `c ∈ cs`. -/
theorem branchSubgroup_le_iff {τ₀ : Perm Ω} {cs : List (PermCoset Ω)} {H : Subgroup (Perm Ω)} :
    branchSubgroup τ₀ cs ≤ H ↔
      (∀ c ∈ cs, c.group ≤ H) ∧ ∀ c ∈ cs, τ₀⁻¹ * c.rep ∈ H := by
  rw [branchSubgroup_eq_closure, Subgroup.closure_le, Set.union_subset_iff]
  constructor
  · rintro ⟨hG, hR⟩
    refine ⟨fun c hc g hg => hG (Set.mem_iUnion₂.2 ⟨c, hc, hg⟩), fun c hc => hR ⟨c, hc, rfl⟩⟩
  · rintro ⟨hG, hR⟩
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨c, hc, hg'⟩ := Set.mem_iUnion₂.1 hg
      exact hG c hc hg'
    · rintro g ⟨c, hc, rfl⟩
      exact hR c hc

/-- Appending a single branch coset `b` joins its subgroup `b.group` and representative difference
`τ₀⁻¹ * b.rep` into `branchSubgroup`. -/
theorem branchSubgroup_append_singleton (τ₀ : Perm Ω) (cs : List (PermCoset Ω))
    (b : PermCoset Ω) :
    branchSubgroup τ₀ (cs ++ [b]) =
      branchSubgroup τ₀ cs ⊔ b.group ⊔ Subgroup.closure {τ₀⁻¹ * b.rep} := by
  have hmemG {l : List (PermCoset Ω)} {pc} (hpc : pc ∈ l) {g} (hg : g ∈ pc.group) :
      g ∈ branchSubgroup τ₀ l :=
    (branchSubgroup_eq_closure τ₀ l).symm ▸
      Subgroup.subset_closure (Or.inl (Set.mem_iUnion₂.2 ⟨pc, hpc, hg⟩))
  have hmemR {l : List (PermCoset Ω)} {pc} (hpc : pc ∈ l) : τ₀⁻¹ * pc.rep ∈ branchSubgroup τ₀ l :=
    (branchSubgroup_eq_closure τ₀ l).symm ▸ Subgroup.subset_closure (Or.inr ⟨pc, hpc, rfl⟩)
  exact le_antisymm (branchSubgroup_le_iff.2
      ⟨fun _ hpc _ hg => (List.mem_append.1 hpc).elim
        (fun h => Subgroup.mem_sup_left (Subgroup.mem_sup_left (hmemG h hg)))
        (fun h => Subgroup.mem_sup_left (Subgroup.mem_sup_right (List.mem_singleton.1 h ▸ hg))),
       fun _ hpc => (List.mem_append.1 hpc).elim
        (fun h => Subgroup.mem_sup_left (Subgroup.mem_sup_left (hmemR h)))
        fun h => List.mem_singleton.1 h ▸
          Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton_self _))⟩)
    (sup_le (sup_le (branchSubgroup_le_iff.2
        ⟨fun _ h _ hg => hmemG (List.mem_append_left _ h) hg,
         fun _ h => hmemR (List.mem_append_left _ h)⟩)
      fun _ hg => hmemG (List.mem_append_right _ List.mem_cons_self) hg)
      ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2
        (hmemR (List.mem_append_right _ List.mem_cons_self)))))

/-- A singleton branch list anchored at its own representative recovers its subgroup `c.group`. -/
@[simp, scoped grind =] theorem branchSubgroup_singleton (c : PermCoset Ω) :
    branchSubgroup c.rep [c] = c.group := by
  have h := branchSubgroup_append_singleton c.rep [] c
  rw [List.nil_append, branchSubgroup_nil, bot_sup_eq, inv_mul_cancel,
    Subgroup.closure_singleton_one, sup_bot_eq] at h
  exact h

/-- Combine a list of branch answers into a single `IsoAnswer`. -/
def combineBranches (as : List (IsoAnswer Ω)) : IsoAnswer Ω :=
  match successes as with
  | [] => empty
  | c₀ :: cs => ofCoset c₀.rep (branchSubgroup c₀.rep (c₀ :: cs))

/-- When no branch succeeds, `combineBranches` returns `IsoAnswer.empty`. -/
theorem combineBranches_of_successes_nil {as : List (IsoAnswer Ω)} (h : successes as = []) :
    combineBranches as = empty := by
  unfold combineBranches
  rw [h]

/-- When at least one branch succeeds, `combineBranches` returns the coset through the first
successful representative generated by `branchSubgroup`. -/
theorem combineBranches_of_successes_cons {as : List (IsoAnswer Ω)} {c₀ : PermCoset Ω}
    {cs : List (PermCoset Ω)} (h : successes as = c₀ :: cs) :
    combineBranches as = ofCoset c₀.rep (branchSubgroup c₀.rep (c₀ :: cs)) := by
  unfold combineBranches
  rw [h]

/-- `combineBranches [] = IsoAnswer.empty`. -/
@[simp, scoped grind =] theorem combineBranches_nil :
    combineBranches ([] : List (IsoAnswer Ω)) = empty :=
  combineBranches_of_successes_nil successes_nil

/-- Leading empty branch answers do not affect `combineBranches`. -/
@[simp, scoped grind =] theorem combineBranches_cons_empty (as : List (IsoAnswer Ω)) :
    combineBranches (empty :: as) = combineBranches as := by
  unfold combineBranches
  rw [successes_cons_empty]

/-- Combining branches starting with a nonempty answer uses its representative as base. -/
theorem combineBranches_cons_ofCoset (τ : Perm Ω) (H : Subgroup (Perm Ω))
    (as : List (IsoAnswer Ω)) :
    combineBranches (ofCoset τ H :: as) =
      ofCoset τ (branchSubgroup τ (⟨τ, H⟩ :: successes as)) :=
  combineBranches_of_successes_cons (successes_cons_ofCoset τ H as)

/-- The union of all denoted branch sets equals the union of the successful branch cosets. -/
theorem denote_eq_iUnion_successes (as : List (IsoAnswer Ω)) :
    (⋃ a ∈ as, a.denote) = ⋃ c ∈ successes as, c.denote := by
  induction as with
  | nil => simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, successes_nil]
  | cons a as ih =>
    rcases a with ⟨_ | c⟩
    · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, denote_mk_none, Set.empty_union,
        successes, List.filterMap_cons] at ih ⊢
      exact ih
    · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, denote_mk_some,
        successes, List.filterMap_cons] at ih ⊢
      rw [ih]

/-- **Subgroup branch combination.** Given a left cover `rs` of `G` by cosets of `K ≤ G` and
correct branch answers `as`, `combineBranches as` is a correct answer for `σ • G`. -/
theorem IsCorrect.combineBranches {W : Set Ω} {σ : Perm Ω} {G K : Subgroup (Perm Ω)} {x y : Ω → α}
    (hW : IsInvariant G W) {rs : List (Perm Ω)}
    (hr : IsLeftCover G K fun i : Fin rs.length => rs[i]) (hK : K ≤ G)
    {as : List (IsoAnswer Ω)} (hlen : as.length = rs.length)
    (ha : ∀ i : Fin rs.length, IsCorrect as[i.cast hlen.symm] W (σ * rs[i]) K x y) :
    IsCorrect (combineBranches as) W σ G x y := by
  have hcover : iso W σ G x y = ⋃ a ∈ as, a.denote := by
    rw [iso_eq_iUnion_of_isLeftCover hr hK]
    have hbranches : (⋃ i : Fin rs.length, iso W (σ * rs[i]) K x y) =
        ⋃ i : Fin rs.length, as[i.cast hlen.symm].denote :=
      Set.iUnion_congr fun i => (ha i).symm
    rw [hbranches]
    ext g
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨as[i.cast hlen.symm], List.getElem_mem _, hi⟩
    · rintro ⟨a, ha', hg⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
      exact ⟨⟨j, hlen ▸ hj⟩, hg⟩
  rw [denote_eq_iUnion_successes] at hcover
  unfold IsoAnswer.combineBranches IsCorrect
  rcases hs : successes as with _ | ⟨c₀, cs⟩
  · rw [hs] at hcover
    simpa only [denote_empty, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty] using
      hcover.symm
  · rw [hs] at hcover
    simp only [denote_ofCoset]
    set L : List (PermCoset Ω) := c₀ :: cs with hL
    have hS : iso W σ G x y = ⋃ i : Fin L.length, L[i].rep • (L[i].group : Set (Perm Ω)) := by
      rw [hcover]
      ext g
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc, hg⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact ⟨⟨j, hj⟩, hg⟩
      · rintro ⟨i, hg⟩
        exact ⟨L[i], List.getElem_mem _, hg⟩
    have h0pos : 0 < L.length := by simp only [hL, List.length_cons, Nat.zero_lt_succ]
    let i₀ : Fin L.length := ⟨0, h0pos⟩
    have h0 : L[i₀].rep = c₀.rep := rfl
    rw [iso_eq_smul_closure_of_iso_eq_iUnion hW hS i₀, h0]
    congr 2
    unfold branchSubgroup
    congr 1
    ext g
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq, SetLike.mem_coe,
      exists_prop]
    constructor
    · rintro (⟨c, hc, hg⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact Or.inl ⟨⟨j, hj⟩, hg⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact Or.inr ⟨⟨j, hj⟩, rfl⟩
    · rintro (⟨i, hg⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨L[i], List.getElem_mem _, hg⟩
      · exact Or.inr ⟨L[i], List.getElem_mem _, rfl⟩

end IsoAnswer

/-! ### 8. Window restriction and lifting -/

section Restriction

variable {Ω α β : Type*} {G : Subgroup (Perm Ω)} {W : Set Ω}

/-- Restriction of an element `g ∈ G` to a `G`-invariant window `W`, as a permutation of `W`. -/
private def restrictPerm (hW : IsInvariant G W) (g : G) : Perm W :=
  (g : Perm Ω).subtypePerm fun _ => hW.apply_mem_iff g.property

/-- Induced homomorphism `G →* Perm α` obtained by restricting `G` to a `G`-invariant window `W`
and transporting along `e : α ≃ W`. -/
def restrictHom (hW : IsInvariant G W) (e : α ≃ W) : G →* Perm α where
  toFun g := e.symm.permCongr (restrictPerm hW g)
  map_one' := by
    ext j
    simp only [restrictPerm, Equiv.permCongr_apply, Subgroup.coe_one, Perm.coe_one, id_eq,
      Equiv.symm_symm, Perm.subtypePerm_apply, Subtype.coe_eta, Equiv.symm_apply_apply]
  map_mul' g h := by
    ext j
    simp only [restrictPerm, Equiv.permCongr_apply, Subgroup.coe_mul, Perm.mul_apply,
      Perm.subtypePerm_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Defining equivariance equation `e (restrictHom hW e g j) = g (e j)`. -/
@[simp, scoped grind =] theorem restrictHom_apply (hW : IsInvariant G W) (e : α ≃ W)
    (g : G) (j : α) :
    (e (restrictHom hW e g j) : Ω) = (g : Perm Ω) (e j) := by
  simp only [restrictHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    Equiv.apply_symm_apply, Equiv.symm_symm, restrictPerm, Perm.subtypePerm_apply]

/-- Extensionality characterization of `restrictHom hW e g = π`. -/
theorem restrictHom_eq_iff (hW : IsInvariant G W) (e : α ≃ W) (g : G) (π : Perm α) :
    restrictHom hW e g = π ↔ ∀ j, (g : Perm Ω) (e j) = e (π j) := by
  constructor
  · rintro rfl j
    exact (restrictHom_apply hW e g j).symm
  · intro h
    ext j
    exact e.injective (Subtype.ext ((restrictHom_apply hW e g j).trans (h j)))

/-- An element `g ∈ G` acts trivially on `W` iff it belongs to `pointwiseStab G W`. -/
theorem restrictHom_eq_one_iff (hW : IsInvariant G W) (e : α ≃ W) (g : G) :
    restrictHom hW e g = 1 ↔ (g : Perm Ω) ∈ pointwiseStab G W := by
  rw [restrictHom_eq_iff, mem_pointwiseStab]
  simp only [Perm.coe_one, id_eq]
  constructor
  · intro h
    refine ⟨g.property, fun u hu => ?_⟩
    simpa only [Equiv.apply_symm_apply] using h (e.symm ⟨u, hu⟩)
  · rintro ⟨-, h⟩ j
    exact h _ (e j).property

/-- The image of `(restrictHom hW e).ker` in `Perm Ω` is `pointwiseStab G W`. -/
theorem map_ker_restrictHom (hW : IsInvariant G W) (e : α ≃ W) :
    (restrictHom hW e).ker.map G.subtype = pointwiseStab G W := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact (restrictHom_eq_one_iff hW e g').1 hg'
  · intro hg
    exact ⟨⟨g, hg.1⟩, (restrictHom_eq_one_iff hW e _).2 hg, rfl⟩

/-- Matching on `W` is equivalent to matching of the restricted permutation on `Set.univ`. -/
theorem matches_restrict (hW : IsInvariant G W) (e : α ≃ W) (g : G) (x y : Ω → β) :
    Matches W g x y ↔
      Matches Set.univ (restrictHom hW e g) (fun j => x (e j)) (fun j => y (e j)) := by
  simp only [Matches, Set.mem_univ, true_implies, restrictHom_apply]
  constructor
  · intro h j
    exact h _ (e j).property
  · intro h u hu
    simpa only [Equiv.apply_symm_apply] using h (e.symm ⟨u, hu⟩)

/-- Membership in `iso W 1 G x y` via restriction to `W`. -/
theorem mem_iso_one_iff_restrict (hW : IsInvariant G W) (e : α ≃ W) {x y : Ω → β} {g : Perm Ω} :
    g ∈ iso W 1 G x y ↔ ∃ hg : g ∈ G, restrictHom hW e ⟨g, hg⟩ ∈
      iso Set.univ 1 (restrictHom hW e).range (fun j => x (e j)) (fun j => y (e j)) := by
  rw [mem_iso_one]
  constructor
  · rintro ⟨hg, hm⟩
    refine ⟨hg, ?_⟩
    rw [mem_iso_one]
    exact ⟨⟨⟨g, hg⟩, rfl⟩, (matches_restrict hW e ⟨g, hg⟩ x y).1 hm⟩
  · rintro ⟨hg, h⟩
    rw [mem_iso_one] at h
    exact ⟨hg, (matches_restrict hW e ⟨g, hg⟩ x y).2 h.2⟩

/-- Empty restricted solution set implies empty original solution set (normalized). -/
theorem iso_one_eq_empty_of_restrict (hW : IsInvariant G W) (e : α ≃ W) {x y : Ω → β}
    (h : iso Set.univ 1 (restrictHom hW e).range (fun j => x (e j)) (fun j => y (e j)) = ∅) :
    iso W 1 G x y = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  obtain ⟨_, hr⟩ := (mem_iso_one_iff_restrict hW e).1 hg
  rw [h] at hr
  exact hr

/-- **Lifting a restricted coset answer (normalized).** The pointwise stabilizer
`pointwiseStab G W` always joins the lifted generating set `L`. -/
theorem iso_one_eq_of_restrict (hW : IsInvariant G W) (e : α ≃ W) {x y : Ω → β}
    {τ' : Perm α} {H' : Subgroup (Perm α)}
    (h : iso Set.univ 1 (restrictHom hW e).range (fun j => x (e j)) (fun j => y (e j)) =
      τ' • (H' : Set (Perm α)))
    {τ : Perm Ω} (hτ : τ ∈ G) (hττ : restrictHom hW e ⟨τ, hτ⟩ = τ') {L : Set (Perm Ω)}
    (hLG : L ⊆ G)
    (hL : Subgroup.closure {π | ∃ l, ∃ hl : l ∈ G, l ∈ L ∧ restrictHom hW e ⟨l, hl⟩ = π} = H') :
    iso W 1 G x y =
      τ • ((Subgroup.closure L ⊔ pointwiseStab G W : Subgroup (Perm Ω)) : Set (Perm Ω)) := by
  set ρ := restrictHom hW e
  set LG : Set G := {g | (g : Perm Ω) ∈ L}
  have himg : ρ '' LG = {π | ∃ l, ∃ hl : l ∈ G, l ∈ L ∧ ρ ⟨l, hl⟩ = π} := by
    ext π
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, g.property, hg, rfl⟩
    · rintro ⟨l, hl, hlL, rfl⟩
      exact ⟨⟨l, hl⟩, hlL, rfl⟩
  have hH' : H' = (Subgroup.closure LG).map ρ := by
    rw [MonoidHom.map_closure, himg, hL]
  have hsub : G.subtype '' LG = L := by
    ext g
    constructor
    · rintro ⟨g', hg', rfl⟩
      exact hg'
    · intro hg
      exact ⟨⟨g, hLG hg⟩, hg, rfl⟩
  have hS : (H'.comap ρ).map G.subtype = Subgroup.closure L ⊔ pointwiseStab G W := by
    rw [hH', Subgroup.comap_map_eq, Subgroup.map_sup, MonoidHom.map_closure, hsub,
      map_ker_restrictHom]
  rw [← hS]
  ext g
  rw [mem_iso_one_iff_restrict hW e, h, mem_leftCoset_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨hg, hgH⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe] at hgH
    refine ⟨⟨τ⁻¹ * g, G.mul_mem (G.inv_mem hτ) hg⟩, ?_, rfl⟩
    change ρ (⟨τ, hτ⟩⁻¹ * ⟨g, hg⟩) ∈ H'
    rw [map_mul, map_inv, hττ]
    exact hgH
  · rintro ⟨g', hg', hgg'⟩
    have hg : g ∈ G := by
      rw [Subgroup.coe_subtype] at hgg'
      have hmul : g = τ * (g' : Perm Ω) := by rw [hgg']; group
      rw [hmul]
      exact G.mul_mem hτ g'.property
    refine ⟨hg, ?_⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe]
    have he : (⟨τ, hτ⟩⁻¹ * ⟨g, hg⟩ : G) = g' := Subtype.ext (by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_subtype] using hgg'.symm)
    rw [← hττ, ← map_inv, ← map_mul, he]
    exact hg'

/-- The pointwise stabilizer of `W` lies inside `aut hW x` for every string `x`. -/
theorem pointwiseStab_le_aut (hW : IsInvariant G W) (x : Ω → β) :
    pointwiseStab G W ≤ aut hW x := by
  intro g hg
  obtain ⟨hgG, hfix⟩ := mem_pointwiseStab.1 hg
  rw [mem_aut]
  exact ⟨hgG, fun u hu => by rw [hfix u hu]⟩

/-- **Lifting a restricted coset answer with an outer coset shift `σ`.** -/
theorem iso_eq_of_restrict (hW : IsInvariant G W) (e : α ≃ W) {x y : Ω → β} (σ : Perm Ω)
    {τ' : Perm α} {H' : Subgroup (Perm α)}
    (h : iso Set.univ 1 (restrictHom hW e).range (fun j => x (e j)) (fun j => y (σ (e j))) =
      τ' • (H' : Set (Perm α)))
    {τ : Perm Ω} (hτ : τ ∈ G) (hττ : restrictHom hW e ⟨τ, hτ⟩ = τ') {L : Set (Perm Ω)}
    (hLG : L ⊆ G)
    (hL : Subgroup.closure {π | ∃ l, ∃ hl : l ∈ G, l ∈ L ∧ restrictHom hW e ⟨l, hl⟩ = π} = H') :
    iso W σ G x y =
      (σ * τ) • ((Subgroup.closure L ⊔ pointwiseStab G W : Subgroup (Perm Ω)) : Set (Perm Ω)) := by
  rw [iso_eq_smul_iso_one, iso_one_eq_of_restrict hW e (y := fun u => y (σ u)) h hτ hττ hLG hL,
    smul_smul]

/-- Empty restricted solution set implies empty original solution set (arbitrary shift `σ`). -/
theorem iso_eq_empty_of_restrict (hW : IsInvariant G W) (e : α ≃ W) {x y : Ω → β} (σ : Perm Ω)
    (h : iso Set.univ 1 (restrictHom hW e).range (fun j => x (e j)) (fun j => y (σ (e j))) = ∅) :
    iso W σ G x y = ∅ := by
  rw [iso_eq_smul_iso_one, iso_one_eq_empty_of_restrict hW e (y := fun u => y (σ u)) h,
    Set.smul_set_empty]

end Restriction

/-! ### 9. Block-system semantics -/

section Blocks

variable {Ω α : Type*}

/-- A list `bs` of sets partitions the window `W` into nonempty pairwise-disjoint blocks. -/
structure IsBlockPartition (W : Set Ω) (bs : List (Set Ω)) : Prop where
  /-- The blocks cover `W` exactly. -/
  cover : seqUnion bs = W
  /-- Every block in `bs` is nonempty. -/
  nonempty : ∀ B ∈ bs, B.Nonempty
  /-- Distinct entries in `bs` are disjoint. -/
  pairwiseDisjoint : bs.Pairwise Disjoint

/-- A block partition has no duplicate blocks. -/
theorem IsBlockPartition.nodup {W : Set Ω} {bs : List (Set Ω)} (hbs : IsBlockPartition W bs) :
    bs.Nodup :=
  hbs.pairwiseDisjoint.imp_of_mem fun {B₁ _} hB₁ _ hdisj heq => by
    rw [← heq] at hdisj
    obtain ⟨u, hu⟩ := hbs.nonempty B₁ hB₁
    exact Set.disjoint_left.1 hdisj hu hu

/-- Two blocks in a block partition that share a point are equal. -/
theorem IsBlockPartition.eq_of_mem {W : Set Ω} {bs : List (Set Ω)} (hbs : IsBlockPartition W bs)
    {B₁ B₂ : Set Ω} (hB₁ : B₁ ∈ bs) (hB₂ : B₂ ∈ bs) {u : Ω} (hu₁ : u ∈ B₁) (hu₂ : u ∈ B₂) :
    B₁ = B₂ := by
  rcases hbs with ⟨-, -, hdisj⟩
  induction bs with
  | nil => exact (List.not_mem_nil hB₁).elim
  | cons B bs ih =>
    rw [List.pairwise_cons] at hdisj
    rcases List.mem_cons.1 hB₁ with rfl | hB₁' <;> rcases List.mem_cons.1 hB₂ with rfl | hB₂'
    · rfl
    · exact False.elim (Set.disjoint_left.1 (hdisj.1 B₂ hB₂') hu₁ hu₂)
    · exact False.elim (Set.disjoint_left.1 (hdisj.1 B₁ hB₁').symm hu₁ hu₂)
    · exact ih hB₁' hB₂' hdisj.2

/-- Every point of `W` belongs to a unique block in `bs`. -/
theorem IsBlockPartition.existsUnique_mem {W : Set Ω} {bs : List (Set Ω)}
    (hbs : IsBlockPartition W bs) {u : Ω} (hu : u ∈ W) :
    ∃! B, B ∈ bs ∧ u ∈ B := by
  rw [← hbs.cover, mem_seqUnion] at hu
  obtain ⟨B, hB, huB⟩ := hu
  exact ⟨B, ⟨hB, huB⟩, fun B' ⟨hB', huB'⟩ => hbs.eq_of_mem hB' hB huB' huB⟩

/-- The group `G` permutes the block family `bs`: every `g ∈ G` maps each block into a block. -/
def PermutesBlocks (G : Subgroup (Perm Ω)) (bs : List (Set Ω)) : Prop :=
  ∀ g ∈ G, ∀ B ∈ bs, ∃ B' ∈ bs, ∀ u ∈ B, g u ∈ B'

/-- Pointwise characterization of `PermutesBlocks G bs`. -/
theorem permutesBlocks_iff {G : Subgroup (Perm Ω)} {bs : List (Set Ω)} :
    PermutesBlocks G bs ↔ ∀ g ∈ G, ∀ B ∈ bs, ∃ B' ∈ bs, ∀ u ∈ B, g u ∈ B' := by
  rfl

/-- If `G` permutes the block family `bs`, then the covered window `seqUnion bs` is
`G`-invariant. -/
theorem PermutesBlocks.isInvariant_seqUnion {G : Subgroup (Perm Ω)} {bs : List (Set Ω)}
    (hpb : PermutesBlocks G bs) : IsInvariant G (seqUnion bs) := by
  intro g hg u hu
  obtain ⟨B, hB, huB⟩ := mem_seqUnion.1 hu
  obtain ⟨B', hB', hmap⟩ := hpb g hg B hB
  exact mem_seqUnion.2 ⟨B', hB', hmap u huB⟩

/-- If `G` permutes a block partition `bs` and `g ∈ G` maps `B ∈ bs` into `B' ∈ bs`, then `g` maps
`B` onto `B'`. -/
theorem PermutesBlocks.image_eq {W : Set Ω} {bs : List (Set Ω)} (hbs : IsBlockPartition W bs)
    {G : Subgroup (Perm Ω)} (hpb : PermutesBlocks G bs) {g : Perm Ω} (hg : g ∈ G)
    {B B' : Set Ω} (hB : B ∈ bs) (hB' : B' ∈ bs) (hmap : ∀ u ∈ B, g u ∈ B') :
    g '' B = B' := by
  refine Set.Subset.antisymm (fun _ ⟨u, hu, hgu⟩ => hgu ▸ hmap u hu) fun v hv => ?_
  obtain ⟨B'', hB'', hinv⟩ := hpb g⁻¹ (G.inv_mem hg) B' hB'
  obtain ⟨u₀, hu₀⟩ := hbs.nonempty B hB
  have hu₀'' : u₀ ∈ B'' := by
    have h := hinv (g u₀) (hmap u₀ hu₀)
    rwa [show g⁻¹ (g u₀) = u₀ from Equiv.symm_apply_apply g u₀] at h
  have hBB'' : B'' = B := hbs.eq_of_mem hB'' hB hu₀'' hu₀
  exact ⟨g⁻¹ v, hBB'' ▸ hinv v hv, Equiv.apply_symm_apply g v⟩

/-- The block kernel of `G` on `bs`: elements of `G` fixing every block in `bs` setwise. -/
def blockKernel (G : Subgroup (Perm Ω)) (bs : List (Set Ω)) : Subgroup (Perm Ω) where
  carrier := {g | g ∈ G ∧ ∀ B ∈ bs, ∀ u, g u ∈ B ↔ u ∈ B}
  one_mem' := ⟨G.one_mem, fun _ _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    exact ⟨G.mul_mem hg hh, fun B hB u => (hg' B hB (h u)).trans (hh' B hB u)⟩
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨G.inv_mem hg, fun B hB u => ?_⟩
    have hinv := (hg' B hB (g⁻¹ u)).symm
    rwa [show g (g⁻¹ u) = u from Equiv.apply_symm_apply g u] at hinv

/-- Membership characterization for `blockKernel G bs`. -/
@[simp] theorem mem_blockKernel {G : Subgroup (Perm Ω)} {bs : List (Set Ω)} {g : Perm Ω} :
    g ∈ blockKernel G bs ↔ g ∈ G ∧ ∀ B ∈ bs, ∀ u, g u ∈ B ↔ u ∈ B :=
  Iff.rfl

/-- `blockKernel G bs` is a subgroup of `G`. -/
theorem blockKernel_le (G : Subgroup (Perm Ω)) (bs : List (Set Ω)) : blockKernel G bs ≤ G :=
  fun _ h => h.1

scoped grind_pattern blockKernel_le => blockKernel G bs

/-- When `G` permutes a block partition `bs`, `blockKernel G bs` is normal in `G`. -/
theorem PermutesBlocks.normal_blockKernel {W : Set Ω} {bs : List (Set Ω)}
    (hbs : IsBlockPartition W bs) {G : Subgroup (Perm Ω)} (hpb : PermutesBlocks G bs) :
    ((blockKernel G bs).subgroupOf G).Normal := by
  constructor
  intro k hk g
  rw [Subgroup.mem_subgroupOf, mem_blockKernel] at hk ⊢
  refine ⟨(g * k * g⁻¹).property, fun B hB u => ?_⟩
  let g' : Perm Ω := g
  obtain ⟨B', hB', hmap⟩ := hpb g'⁻¹ (G.inv_mem g.property) B hB
  have himg : ⇑g'⁻¹ '' B = B' :=
    hpb.image_eq hbs (G.inv_mem g.property) hB hB' hmap
  have hiff : ∀ w, g' w ∈ B ↔ w ∈ B' := fun w => by
    rw [← himg]
    exact ⟨fun hw => ⟨g' w, hw, Equiv.symm_apply_apply g' w⟩,
      fun ⟨v, hv, hgv⟩ =>
        ((Equiv.apply_symm_apply g' v).symm.trans (congrArg g' hgv)) ▸ hv⟩
  change g' ((k : Perm Ω) (g'⁻¹ u)) ∈ B ↔ u ∈ B
  rw [hiff, hk.2 B' hB', ← hiff, show g' (g'⁻¹ u) = u from Equiv.apply_symm_apply g' u]

/-- When every block in `bs` is finite, forward preservation suffices for membership in
`blockKernel G bs`. -/
theorem mem_blockKernel_of_finite {G : Subgroup (Perm Ω)} {bs : List (Set Ω)}
    (hfin : ∀ B ∈ bs, B.Finite) {g : Perm Ω} :
    g ∈ blockKernel G bs ↔ g ∈ G ∧ ∀ B ∈ bs, ∀ u ∈ B, g u ∈ B := by
  rw [mem_blockKernel]
  refine and_congr_right fun _ => forall₂_congr fun B hB =>
    ⟨fun h u hu => (h u).2 hu, fun h u => ?_⟩
  have himg := image_eq_of_mapsTo_of_finite (hfin B hB) h
  refine ⟨fun hgu => ?_, h u⟩
  have hmem : g u ∈ g '' B := himg.symm ▸ hgu
  obtain ⟨v, hv, hgv⟩ := hmem
  exact g.injective hgv ▸ hv

/-- Every block `B ∈ bs` is invariant under any subgroup `H ≤ blockKernel G bs`. -/
theorem isInvariant_of_le_blockKernel {G H : Subgroup (Perm Ω)} {bs : List (Set Ω)}
    (hH : H ≤ blockKernel G bs) {B : Set Ω} (hB : B ∈ bs) : IsInvariant H B :=
  fun _ hg u hu => ((hH hg).2 B hB u).2 hu

/-- **Block-system decomposition.** Given a window cover `seqUnion bs = W` and a left cover `r` of
`G` by cosets of a subgroup `K ≤ blockKernel G bs`, `iso W σ G x y` splits along `r` into branches
over `K` on `seqUnion bs`, where every block `B ∈ bs` is `K`-invariant (ready for sequential window
processing). -/
theorem iso_eq_iUnion_of_blockKernel {W : Set Ω} {bs : List (Set Ω)}
    (hcover : seqUnion bs = W) {G K : Subgroup (Perm Ω)} {ι : Type*} {r : ι → Perm Ω}
    (hr : IsLeftCover G K r) (hK : K ≤ blockKernel G bs) (σ : Perm Ω) (x y : Ω → α) :
    iso W σ G x y = ⋃ i, iso (seqUnion bs) (σ * r i) K x y ∧
      ∀ B ∈ bs, IsInvariant K B :=
  ⟨hcover ▸ iso_eq_iUnion_of_isLeftCover hr (hK.trans (blockKernel_le G bs)),
    fun _ hB => isInvariant_of_le_blockKernel hK hB⟩

end Blocks

end Cslib.GroupTheory.StringIso
