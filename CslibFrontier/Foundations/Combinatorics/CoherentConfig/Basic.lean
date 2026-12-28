/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv

/-!
# Coherent Configurations, Twins, Individualized Skeletons, and Color Components

Foundational theory of `k`-ary and classical (`k = 2`) coherent configurations over arbitrary
color types `α`, including vertex fibers, cliques, twin equivalence classes (in configurations
and bipartite graphs), individualized `1`- and `2`-skeletons, automorphism equivariance, and
color-graph connected components.

## Main definitions

* `Cslib.Combinatorics.CoherentConfig.IsConfig`, `Cslib.Combinatorics.CoherentConfig.cvec`,
  `Cslib.Combinatorics.CoherentConfig.IsCoherent`,
  `Cslib.Combinatorics.CoherentConfig.IsCoherent2`: `k`-ary and classical coherent configurations.
* `Cslib.Combinatorics.CoherentConfig.fiber`, `Cslib.Combinatorics.CoherentConfig.fiberOn`,
  `Cslib.Combinatorics.CoherentConfig.IsClique`: diagonal fibers and monochromatic cliques.
* `Cslib.Combinatorics.CoherentConfig.IsTwin`, `Cslib.Combinatorics.CoherentConfig.IsTwin2`,
  `Cslib.Combinatorics.CoherentConfig.bipTwinClass`: configuration and bipartite twin classes.
* `Cslib.Combinatorics.CoherentConfig.pad1`, `Cslib.Combinatorics.CoherentConfig.pad2`,
  `Cslib.Combinatorics.CoherentConfig.skel1`, `Cslib.Combinatorics.CoherentConfig.skel2`,
  `Cslib.Combinatorics.CoherentConfig.cls1`: individualization and `1`- and `2`-skeletons.
* `Cslib.Combinatorics.CoherentConfig.IsCoh2On`, `Cslib.Combinatorics.CoherentConfig.IsHomog`,
  `Cslib.Combinatorics.CoherentConfig.offCols`, `Cslib.Combinatorics.CoherentConfig.ColorAdj`,
  `Cslib.Combinatorics.CoherentConfig.colorComp`,
  `Cslib.Combinatorics.CoherentConfig.IsPrimitive`,
  `Cslib.Combinatorics.CoherentConfig.IsUniprimitive`: finite-subset coherent configurations,
  color components, primitivity, and uniprimitivity.

## Main results

* `Cslib.Combinatorics.CoherentConfig.IsCoherent.card_filter_pred`,
  `Cslib.Combinatorics.CoherentConfig.IsCoherent2.card_filter_pred`: color-determined predicate
  counts on color vectors and pair neighborhoods.
* `Cslib.Combinatorics.CoherentConfig.isTwin_equivalence`,
  `Cslib.Combinatorics.CoherentConfig.isTwin2_equivalence`: twinning is an equivalence relation.
* `Cslib.Combinatorics.CoherentConfig.two_mul_card_bipTwinClass_le`,
  `Cslib.Combinatorics.CoherentConfig.bipTwinClass_split`: bipartite twin-class half-size bound
  and twin-splitting lemma.
* `Cslib.Combinatorics.CoherentConfig.isCoherent2_skel2`,
  `Cslib.Combinatorics.CoherentConfig.isCoherent2_restrict`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.subset`: coherence of individualized `2`-skeletons
  and fiber restrictions.
* `Cslib.Combinatorics.CoherentConfig.IsCoherent.comp_equiv`,
  `Cslib.Combinatorics.CoherentConfig.IsCoherent2.comp_equiv`,
  `Cslib.Combinatorics.CoherentConfig.skel1_relabel`,
  `Cslib.Combinatorics.CoherentConfig.skel2_relabel`: equivalence pullback and permutation
  equivariance.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [Basic.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/Basic.lean),
  [Skeleton.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/Skeleton.lean),
  and [BipGraph.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/BipGraph.lean).
  Modified per Apache-2.0 Section 4(b): generalized color types to arbitrary `α` via `Nat.card`,
  replaced conjunction encodings with named `Prop`-valued structures, dropped the unused length
  hypothesis on `skel1_append`, compressed predicate counting via
  `exists_apply_eq_iff_card_fiber_eq`, and added twin-equivalence, equivariance, scoped
  `simp`/`grind` APIs, and boundary witnesses.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism].
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Sections 2.3, 2.4, and 5.2 (Definitions
  2.5, 2.8, 2.14; Exercises 2.11, 2.12, 2.13, 5.4, 5.5).
-/

public section

namespace Cslib.Combinatorics.CoherentConfig

open Finset Function
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_card_fiber_eq)

/-! ### `k`-ary and classical configurations -/

section Core

variable {V U α : Type*} {k : ℕ}

/-- A `k`-ary configuration (Helfgott–Bajpai–Dona, Definition 2.5): the color of a `k`-tuple
determines its coordinate-equality pattern and the color of `x ∘ τ` for all `τ : Fin k → Fin k`. -/
structure IsConfig (c : (Fin k → V) → α) : Prop where
  /-- Equal colors imply identical coordinate-equality patterns. -/
  eq_iff : ∀ {x y : Fin k → V}, c x = c y → ∀ i j : Fin k, x i = x j ↔ y i = y j
  /-- Equal colors are preserved under precomposition with any coordinate map. -/
  comp : ∀ {x y : Fin k → V}, c x = c y → ∀ τ : Fin k → Fin k, c (x ∘ τ) = c (y ∘ τ)

/-- The color vector of `x : Fin k → V` at `z : V`: coordinate `j` is `c (update x j z)`. -/
def cvec (c : (Fin k → V) → α) (x : Fin k → V) (z : V) : Fin k → α :=
  fun j => c (update x j z)

/-- Evaluating `cvec` at position `j`. -/
@[simp, scoped grind =]
theorem cvec_apply (c : (Fin k → V) → α) (x : Fin k → V) (z : V) (j : Fin k) :
    cvec c x z j = c (update x j z) := by rw [cvec]

/-- A `k`-ary coherent configuration (Helfgott–Bajpai–Dona, Definition 2.8): a `k`-ary
configuration on a finite type whose color-vector fiber sizes depend only on the tuple color. -/
structure IsCoherent [Finite V] (c : (Fin k → V) → α) : Prop extends IsConfig c where
  /-- The number of points `z` realizing a given color vector `r` depends only on `c x`. -/
  card_cvec_eq : ∀ {x y : Fin k → V}, c x = c y → ∀ r : Fin k → α,
    Nat.card {z : V // cvec c x z = r} = Nat.card {z : V // cvec c y z = r}

/-- A classical (`k = 2`) coherent configuration on a finite type: `c x y` determines whether
`x = y`, the transposed color `c y x`, both diagonal colors `c x x` and `c y y`, and all
intersection numbers `#{z | c x z = r ∧ c z y = s}`. -/
structure IsCoherent2 [Finite V] (c : V → V → α) : Prop where
  /-- The pair color determines equality of its endpoints. -/
  diag_iff : ∀ {x y x' y' : V}, c x y = c x' y' → (x = y ↔ x' = y')
  /-- The pair color determines the transposed pair color. -/
  transpose_eq : ∀ {x y x' y' : V}, c x y = c x' y' → c y x = c y' x'
  /-- The pair color determines the first endpoint's diagonal color. -/
  left_diag_eq : ∀ {x y x' y' : V}, c x y = c x' y' → c x x = c x' x'
  /-- The pair color determines the second endpoint's diagonal color. -/
  right_diag_eq : ∀ {x y x' y' : V}, c x y = c x' y' → c y y = c y' y'
  /-- The intersection number `#{z | c x z = r ∧ c z y = s}` depends only on `c x y`. -/
  inter_card_eq : ∀ {x y x' y' : V}, c x y = c x' y' → ∀ r s : α,
    Nat.card {z : V // c x z = r ∧ c z y = s} = Nat.card {z : V // c x' z = r ∧ c z y' = s}

private theorem natCard_subtype_eq_card_filter [Fintype V] (p : V → Prop) [DecidablePred p] :
    Nat.card {z : V // p z} = (univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem card_filter_comp_of_fiber_eq [Fintype V] {β : Type*} {f g : V → β}
    (hf : ∀ b, Nat.card {z : V // f z = b} = Nat.card {z : V // g z = b})
    (P : β → Prop) [DecidablePred P] :
    (univ.filter fun z => P (f z)).card = (univ.filter fun z => P (g z)).card := by
  obtain ⟨e, he⟩ := exists_apply_eq_iff_card_fiber_eq.mpr hf
  exact card_equiv e fun z => by simp only [mem_filter, mem_univ, true_and, he z]

/-- Construct a `k`-ary coherent configuration from `Finset.filter` counts. -/
theorem IsCoherent.of_card_filter [Fintype V] [DecidableEq α] {c : (Fin k → V) → α}
    (hcfg : IsConfig c)
    (hcnt : ∀ {x y : Fin k → V}, c x = c y → ∀ r : Fin k → α,
      (univ.filter fun z => ∀ j, c (update x j z) = r j).card =
        (univ.filter fun z => ∀ j, c (update y j z) = r j).card) :
    IsCoherent c where
  toIsConfig := hcfg
  card_cvec_eq {x y} hxy r := by
    rw [natCard_subtype_eq_card_filter, natCard_subtype_eq_card_filter]
    have hfun (w : Fin k → V) :
        (univ.filter fun z => cvec c w z = r) =
          univ.filter fun z => ∀ j, c (update w j z) = r j :=
      filter_congr fun _ _ => funext_iff
    rw [hfun x, hfun y]
    exact hcnt hxy r

/-- `Finset.filter` form of `IsCoherent.card_cvec_eq`. -/
theorem IsCoherent.card_filter_cvec_eq [Fintype V] [DecidableEq α] {c : (Fin k → V) → α}
    (hc : IsCoherent c) {x y : Fin k → V} (h : c x = c y) (r : Fin k → α) :
    (univ.filter fun z => cvec c x z = r).card = (univ.filter fun z => cvec c y z = r).card := by
  simpa only [natCard_subtype_eq_card_filter] using hc.card_cvec_eq h r

/-- Counting with an arbitrary predicate on the color vector depends only on the tuple color. -/
theorem IsCoherent.card_filter_pred [Fintype V] {c : (Fin k → V) → α} (hc : IsCoherent c)
    {x y : Fin k → V} (h : c x = c y) (P : (Fin k → α) → Prop) [DecidablePred P] :
    (univ.filter fun z => P (cvec c x z)).card = (univ.filter fun z => P (cvec c y z)).card :=
  card_filter_comp_of_fiber_eq (hc.card_cvec_eq h) P

/-- Construct a classical coherent configuration from `Finset.filter` intersection counts. -/
theorem IsCoherent2.of_card_filter [Fintype V] [DecidableEq α] {c : V → V → α}
    (hdiag : ∀ {x y x' y' : V}, c x y = c x' y' → (x = y ↔ x' = y'))
    (htrans : ∀ {x y x' y' : V}, c x y = c x' y' → c y x = c y' x')
    (hleft : ∀ {x y x' y' : V}, c x y = c x' y' → c x x = c x' x')
    (hright : ∀ {x y x' y' : V}, c x y = c x' y' → c y y = c y' y')
    (hinter : ∀ {x y x' y' : V}, c x y = c x' y' → ∀ r s : α,
      (univ.filter fun z => c x z = r ∧ c z y = s).card =
        (univ.filter fun z => c x' z = r ∧ c z y' = s).card) :
    IsCoherent2 c where
  diag_iff := hdiag
  transpose_eq := htrans
  left_diag_eq := hleft
  right_diag_eq := hright
  inter_card_eq hxy r s := by
    rw [natCard_subtype_eq_card_filter, natCard_subtype_eq_card_filter]
    exact hinter hxy r s

/-- `Finset.filter` form of `IsCoherent2.inter_card_eq`. -/
theorem IsCoherent2.card_filter_inter_eq [Fintype V] [DecidableEq α] {c : V → V → α}
    (hc : IsCoherent2 c) {x y x' y' : V} (h : c x y = c x' y') (r s : α) :
    (univ.filter fun z => c x z = r ∧ c z y = s).card =
      (univ.filter fun z => c x' z = r ∧ c z y' = s).card := by
  simpa only [natCard_subtype_eq_card_filter] using hc.inter_card_eq h r s

/-- Counting with an arbitrary binary predicate on `(c x z, c z y)` depends only on `c x y`. -/
theorem IsCoherent2.card_filter_pred [Fintype V] {c : V → V → α} (hc : IsCoherent2 c)
    {x y x' y' : V} (h : c x y = c x' y') (P : α → α → Prop) [DecidableRel P] :
    (univ.filter fun z => P (c x z) (c z y)).card =
      (univ.filter fun z => P (c x' z) (c z y')).card :=
  card_filter_comp_of_fiber_eq (f := fun z => (c x z, c z y)) (g := fun z => (c x' z, c z y'))
    (fun ⟨r, s⟩ => by simpa only [Prod.mk.injEq] using hc.inter_card_eq h r s)
    (fun q => P q.1 q.2)

/-- Pulling a `k`-ary coherent configuration back along an equivalence preserves coherence. -/
theorem IsCoherent.comp_equiv [Finite V] [Finite U] {c : (Fin k → U) → α}
    (hc : IsCoherent c) (e : V ≃ U) : IsCoherent fun x : Fin k → V => c (⇑e ∘ x) where
  eq_iff h i j := by simpa only [comp_apply, e.injective.eq_iff] using hc.eq_iff h i j
  comp h τ := hc.comp h τ
  card_cvec_eq {x y} h r := by
    have hcard (w : Fin k → V) :
        Nat.card {z : V // cvec (fun t => c (⇑e ∘ t)) w z = r} =
          Nat.card {u : U // cvec c (⇑e ∘ w) u = r} :=
      Nat.card_congr <| Equiv.subtypeEquiv e fun _ => by simp only [cvec, funext_iff, comp_update]
    rw [hcard x, hcard y]
    exact hc.card_cvec_eq h r

/-- Pulling a classical coherent configuration back along an equivalence preserves coherence. -/
theorem IsCoherent2.comp_equiv [Finite V] [Finite U] {c : U → U → α}
    (hc : IsCoherent2 c) (e : V ≃ U) : IsCoherent2 fun x y : V => c (e x) (e y) where
  diag_iff h := by simpa only [e.injective.eq_iff] using hc.diag_iff h
  transpose_eq h := hc.transpose_eq h
  left_diag_eq h := hc.left_diag_eq h
  right_diag_eq h := hc.right_diag_eq h
  inter_card_eq {x y x' y'} h r s := by
    have hcard (a b : V) :
        Nat.card {z : V // c (e a) (e z) = r ∧ c (e z) (e b) = s} =
          Nat.card {u : U // c (e a) u = r ∧ c u (e b) = s} :=
      Nat.card_congr <| Equiv.subtypeEquiv e fun _ => Iff.rfl
    rw [hcard x y, hcard x' y']
    exact hc.inter_card_eq h r s

/-- Relabeling a `k`-ary coherent configuration by a permutation preserves coherence. -/
theorem IsCoherent.relabel [Finite V] {c : (Fin k → V) → α} (hc : IsCoherent c)
    (π : Equiv.Perm V) : IsCoherent fun x : Fin k → V => c (⇑π.symm ∘ x) :=
  hc.comp_equiv π.symm

/-- Relabeling a classical coherent configuration by a permutation preserves coherence. -/
theorem IsCoherent2.relabel [Finite V] {c : V → V → α} (hc : IsCoherent2 c)
    (π : Equiv.Perm V) : IsCoherent2 fun x y : V => c (π.symm x) (π.symm y) :=
  hc.comp_equiv π.symm

end Core

/-! ### Fibers, cliques, and twin equivalence classes -/

section FibersCliquesTwins

variable {V U R α : Type*} {k : ℕ}

/-- The diagonal fiber (vertex color class) of color `κ` in a binary coloring `c`. -/
def fiber [Fintype V] [DecidableEq α] (c : V → V → α) (κ : α) : Finset V :=
  univ.filter fun x => c x x = κ

/-- Membership in a global vertex fiber. -/
@[simp, scoped grind =]
theorem mem_fiber [Fintype V] [DecidableEq α] {c : V → V → α} {κ : α} {x : V} :
    x ∈ fiber c κ ↔ c x x = κ := by simp only [fiber, mem_filter, mem_univ, true_and]

/-- The diagonal fiber of color `κ` restricted to a finite set `S`. -/
def fiberOn [DecidableEq α] (S : Finset R) (c : R → R → α) (κ : α) : Finset R :=
  S.filter fun x => c x x = κ

/-- Membership in a subset vertex fiber. -/
@[simp, scoped grind =]
theorem mem_fiberOn [DecidableEq α] {S : Finset R} {c : R → R → α} {κ : α} {x : R} :
    x ∈ fiberOn S c κ ↔ x ∈ S ∧ c x x = κ := by simp only [fiberOn, mem_filter]

/-- Every subset vertex fiber is contained in `S`. -/
theorem fiberOn_subset [DecidableEq α] (S : Finset R) (c : R → R → α) (κ : α) :
    fiberOn S c κ ⊆ S := filter_subset _ _

/-- Disjointness of fibers with distinct diagonal colors. -/
theorem disjoint_fiberOn [DecidableEq α] (S : Finset R) (c : R → R → α) {κ₁ κ₂ : α}
    (hne : κ₁ ≠ κ₂) : Disjoint (fiberOn S c κ₁) (fiberOn S c κ₂) :=
  disjoint_filter.mpr fun _ _ h₁ h₂ => hne (h₁.symm.trans h₂)

/-- All pairs of distinct points in `C` have the same color. -/
def IsClique (c : V → V → α) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ u' ∈ C, ∀ v' ∈ C, u ≠ v → u' ≠ v' → c u v = c u' v'

/-- Characterization of `IsClique`. -/
theorem isClique_iff {c : V → V → α} {C : Finset V} :
    IsClique c C ↔ ∀ u ∈ C, ∀ v ∈ C, ∀ u' ∈ C, ∀ v' ∈ C, u ≠ v → u' ≠ v' → c u v = c u' v' := by
  rw [IsClique]

/-- Decidability of `IsClique` when vertices and colors have decidable equality. -/
instance [DecidableEq V] [DecidableEq α] (c : V → V → α) (C : Finset V) :
    Decidable (IsClique c C) := decidable_of_iff' _ isClique_iff

/-- The empty set is vacuously a clique. -/
@[simp]
theorem isClique_empty (c : V → V → α) : IsClique c ∅ :=
  isClique_iff.mpr fun _ hu => absurd hu (notMem_empty _)

/-- Every singleton is vacuously a clique. -/
@[simp]
theorem isClique_singleton (c : V → V → α) (x : V) : IsClique c {x} :=
  isClique_iff.mpr fun _ hu _ hv _ _ _ _ huv =>
    absurd ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm) huv

/-- A subset of a clique is a clique. -/
theorem IsClique.subset {c : V → V → α} {C D : Finset V} (hC : IsClique c C) (hDC : D ⊆ C) :
    IsClique c D :=
  isClique_iff.mpr fun u hu v hv u' hu' v' hv' =>
    isClique_iff.mp hC u (hDC hu) v (hDC hv) u' (hDC hu') v' (hDC hv')

/-- Every off-diagonal pair inside a clique has symmetric color. -/
theorem IsClique.symm {c : V → V → α} {C : Finset V} (hC : IsClique c C) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) : c u v = c v u :=
  isClique_iff.mp hC u hu v hv v hv u hu huv huv.symm

/-- `u` and `v` are twins of a `k`-ary coloring `c`: the transposition `(u v)` preserves `c`. -/
def IsTwin [DecidableEq V] (c : (Fin k → V) → α) (u v : V) : Prop :=
  ∀ x : Fin k → V, c (⇑(Equiv.swap u v) ∘ x) = c x

/-- Characterization of `IsTwin`. -/
theorem isTwin_iff [DecidableEq V] {c : (Fin k → V) → α} {u v : V} :
    IsTwin c u v ↔ ∀ x : Fin k → V, c (⇑(Equiv.swap u v) ∘ x) = c x := by rw [IsTwin]

/-- Decidability of `IsTwin` on finite vertex types with decidable color equality. -/
instance [Fintype V] [DecidableEq V] [DecidableEq α] (c : (Fin k → V) → α) (u v : V) :
    Decidable (IsTwin c u v) := decidable_of_iff' _ isTwin_iff

/-- Every point is a twin of itself in a `k`-ary coloring. -/
theorem IsTwin.refl [DecidableEq V] (c : (Fin k → V) → α) (u : V) : IsTwin c u u :=
  isTwin_iff.mpr fun _ => by simp only [Equiv.swap_self, Equiv.coe_refl, id_comp]

/-- Twinning in a `k`-ary coloring is symmetric. -/
theorem IsTwin.symm [DecidableEq V] {c : (Fin k → V) → α} {u v : V} (h : IsTwin c u v) :
    IsTwin c v u := isTwin_iff.mpr fun x => by rw [Equiv.swap_comm]; exact isTwin_iff.mp h x

/-- Twinning in a `k`-ary coloring is transitive. -/
theorem IsTwin.trans [DecidableEq V] {c : (Fin k → V) → α} {u v w : V}
    (huv : IsTwin c u v) (hvw : IsTwin c v w) : IsTwin c u w := by
  by_cases h1 : u = v
  · exact h1 ▸ hvw
  · by_cases h2 : v = w
    · exact h2 ▸ huv
    · by_cases h3 : u = w
      · exact h3 ▸ IsTwin.refl c u
      · refine isTwin_iff.mpr fun x => ?_
        have hswap : ⇑(Equiv.swap u w) ∘ x =
            ⇑(Equiv.swap u v) ∘ (⇑(Equiv.swap v w) ∘ (⇑(Equiv.swap u v) ∘ x)) := by
          funext i
          simp only [comp_apply, Equiv.swap_apply_def]
          split_ifs <;> grind
        rw [hswap, isTwin_iff.mp huv, isTwin_iff.mp hvw, isTwin_iff.mp huv]

/-- `IsTwin c` is an equivalence relation on `V`. -/
theorem isTwin_equivalence [DecidableEq V] (c : (Fin k → V) → α) : Equivalence (IsTwin c) :=
  ⟨IsTwin.refl c, IsTwin.symm, IsTwin.trans⟩

private theorem equiv_swap_apply [DecidableEq V] [DecidableEq U] (e : V ≃ U) (u v z : V) :
    e (Equiv.swap u v z) = Equiv.swap (e u) (e v) (e z) := by
  simp only [Equiv.swap_apply_def, e.injective.eq_iff]
  split_ifs <;> rfl

/-- Twins pull back along an equivalence of vertex types. -/
theorem isTwin_comp_equiv_iff [DecidableEq V] [DecidableEq U] (c : (Fin k → U) → α)
    (e : V ≃ U) (u v : V) :
    IsTwin (fun x : Fin k → V => c (⇑e ∘ x)) u v ↔ IsTwin c (e u) (e v) := by
  have hcomp (x : Fin k → V) :
      ⇑e ∘ (⇑(Equiv.swap u v) ∘ x) = ⇑(Equiv.swap (e u) (e v)) ∘ (⇑e ∘ x) :=
    funext fun i => equiv_swap_apply e u v (x i)
  refine ⟨fun h => isTwin_iff.mpr fun y => ?_, fun h => isTwin_iff.mpr fun x => ?_⟩
  · have hy : ⇑e ∘ (⇑e.symm ∘ y) = y := funext fun i => e.apply_symm_apply (y i)
    have h' := isTwin_iff.mp h (⇑e.symm ∘ y)
    rwa [hcomp, hy] at h'
  · rw [hcomp]
    exact isTwin_iff.mp h (⇑e ∘ x)

/-- `u` and `v` are twins of a binary coloring `c`: `(u v)` preserves `c` on all pairs. -/
def IsTwin2 [DecidableEq V] (c : V → V → α) (u v : V) : Prop :=
  ∀ x y : V, c (Equiv.swap u v x) (Equiv.swap u v y) = c x y

/-- Characterization of `IsTwin2`. -/
theorem isTwin2_iff [DecidableEq V] {c : V → V → α} {u v : V} :
    IsTwin2 c u v ↔ ∀ x y : V, c (Equiv.swap u v x) (Equiv.swap u v y) = c x y := by rw [IsTwin2]

/-- Decidability of `IsTwin2` on finite vertex types with decidable color equality. -/
instance [Fintype V] [DecidableEq V] [DecidableEq α] (c : V → V → α) (u v : V) :
    Decidable (IsTwin2 c u v) := decidable_of_iff' _ isTwin2_iff

/-- Every point is a twin of itself in a binary coloring. -/
theorem IsTwin2.refl [DecidableEq V] (c : V → V → α) (u : V) : IsTwin2 c u u :=
  isTwin2_iff.mpr fun _ _ => by simp only [Equiv.swap_self, Equiv.refl_apply]

/-- Twinning in a binary coloring is symmetric. -/
theorem IsTwin2.symm [DecidableEq V] {c : V → V → α} {u v : V} (h : IsTwin2 c u v) :
    IsTwin2 c v u := isTwin2_iff.mpr fun x y => by rw [Equiv.swap_comm]; exact isTwin2_iff.mp h x y

/-- Twinning in a binary coloring is transitive. -/
theorem IsTwin2.trans [DecidableEq V] {c : V → V → α} {u v w : V}
    (huv : IsTwin2 c u v) (hvw : IsTwin2 c v w) : IsTwin2 c u w := by
  let c' : (Fin 2 → V) → α := fun t => c (t 0) (t 1)
  have hiff (a b : V) : IsTwin2 c a b ↔ IsTwin c' a b :=
    ⟨fun h => isTwin_iff.mpr fun x => isTwin2_iff.mp h (x 0) (x 1),
     fun h => isTwin2_iff.mpr fun x y => by
       simpa [c'] using isTwin_iff.mp h (fun i : Fin 2 => if i = 0 then x else y)⟩
  exact (hiff u w).mpr (((hiff u v).mp huv).trans ((hiff v w).mp hvw))

/-- `IsTwin2 c` is an equivalence relation on `V`. -/
theorem isTwin2_equivalence [DecidableEq V] (c : V → V → α) : Equivalence (IsTwin2 c) :=
  ⟨IsTwin2.refl c, IsTwin2.symm, IsTwin2.trans⟩

/-- Twins of a binary coloring pull back along an equivalence. -/
theorem isTwin2_comp_equiv_iff [DecidableEq V] [DecidableEq U] (c : U → U → α)
    (e : V ≃ U) (u v : V) :
    IsTwin2 (fun x y : V => c (e x) (e y)) u v ↔ IsTwin2 c (e u) (e v) :=
  ⟨fun h => isTwin2_iff.mpr fun a b => by
      simpa only [equiv_swap_apply, e.apply_symm_apply] using
        isTwin2_iff.mp h (e.symm a) (e.symm b),
   fun h => isTwin2_iff.mpr fun x y => by
      simpa only [equiv_swap_apply] using isTwin2_iff.mp h (e x) (e y)⟩

end FibersCliquesTwins

/-! ### Twin classes in bipartite graphs -/

section BipartiteTwins

variable {X Y : Type*}

/-- The twin equivalence class of `x` in `V₁` with respect to adjacency `A` into `V₂`. -/
def bipTwinClass (V₁ : Finset X) (V₂ : Finset Y) (A : X → Y → Bool) (x : X) : Finset X :=
  V₁.filter fun x' => ∀ y ∈ V₂, A x y = A x' y

/-- Membership in a bipartite twin class. -/
@[simp, scoped grind =]
theorem mem_bipTwinClass {V₁ : Finset X} {V₂ : Finset Y} {A : X → Y → Bool} {x x' : X} :
    x' ∈ bipTwinClass V₁ V₂ A x ↔ x' ∈ V₁ ∧ ∀ y ∈ V₂, A x y = A x' y := by
  simp only [bipTwinClass, mem_filter]

/-- Every vertex in `V₁` belongs to its own bipartite twin class. -/
@[scoped grind .]
theorem self_mem_bipTwinClass {V₁ : Finset X} {V₂ : Finset Y} {A : X → Y → Bool} {x : X}
    (hx : x ∈ V₁) : x ∈ bipTwinClass V₁ V₂ A x := mem_bipTwinClass.mpr ⟨hx, fun _ _ => rfl⟩

/-- A bipartite twin class is a subset of `V₁`. -/
theorem bipTwinClass_subset (V₁ : Finset X) (V₂ : Finset Y) (A : X → Y → Bool) (x : X) :
    bipTwinClass V₁ V₂ A x ⊆ V₁ := filter_subset _ _

/-- The cardinality of a bipartite twin class is bounded by `|V₁|`. -/
theorem card_bipTwinClass_le (V₁ : Finset X) (V₂ : Finset Y) (A : X → Y → Bool) (x : X) :
    (bipTwinClass V₁ V₂ A x).card ≤ V₁.card := card_le_card (bipTwinClass_subset V₁ V₂ A x)

scoped grind_pattern card_bipTwinClass_le => (bipTwinClass V₁ V₂ A x).card

/-- Vertices in the same bipartite twin class have the same twin class. -/
theorem bipTwinClass_eq_of_mem {V₁ : Finset X} {V₂ : Finset Y} {A : X → Y → Bool} {x x' : X}
    (h : x' ∈ bipTwinClass V₁ V₂ A x) : bipTwinClass V₁ V₂ A x' = bipTwinClass V₁ V₂ A x := by
  have hx' := (mem_bipTwinClass.mp h).2
  refine Finset.ext fun z => ?_
  simp only [mem_bipTwinClass]
  exact ⟨fun ⟨hz, hzy⟩ => ⟨hz, fun y hy => (hx' y hy).trans (hzy y hy)⟩,
    fun ⟨hz, hzy⟩ => ⟨hz, fun y hy => (hx' y hy).symm.trans (hzy y hy)⟩⟩

/-- Restricting the right side `V₂` can only enlarge bipartite twin classes. -/
theorem bipTwinClass_mono {V₁ : Finset X} {V₂ W₂ : Finset Y} {A : X → Y → Bool} (h : W₂ ⊆ V₂)
    (x : X) : bipTwinClass V₁ V₂ A x ⊆ bipTwinClass V₁ W₂ A x := fun _ hz =>
  let ⟨hz1, hz2⟩ := mem_bipTwinClass.mp hz
  mem_bipTwinClass.mpr ⟨hz1, fun y hy => hz2 y (h hy)⟩

/-- In a nontrivial semiregular bipartite graph, no twin class on the left has more than half of
the vertices (Helfgott–Bajpai–Dona, Exercise 5.4). -/
theorem two_mul_card_bipTwinClass_le {V₁ : Finset X} {V₂ : Finset Y} {A : X → Y → Bool}
    {a b : ℕ} (h₁ : ∀ x ∈ V₁, (V₂.filter fun y => A x y).card = a)
    (h₂ : ∀ y ∈ V₂, (V₁.filter fun x => A x y).card = b)
    (hne : ∃ x ∈ V₁, ∃ y ∈ V₂, A x y = true) (hnc : ∃ x ∈ V₁, ∃ y ∈ V₂, A x y = false)
    (x : X) : 2 * (bipTwinClass V₁ V₂ A x).card ≤ V₁.card := by
  rcases (bipTwinClass V₁ V₂ A x).eq_empty_or_nonempty with hemp | ⟨x', hx'⟩
  · simp [hemp]
  rw [← bipTwinClass_eq_of_mem hx']
  have hx : x' ∈ V₁ := (mem_bipTwinClass.mp hx').1
  obtain ⟨x₀, hx₀, y₀, hy₀, hA₀⟩ := hne
  obtain ⟨x₁, hx₁, y₁, hy₁, hA₁⟩ := hnc
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (V₂.filter fun y => A x' y).card by
    rw [h₁ x' hx, ← h₁ x₀ hx₀]; exact card_pos.mpr ⟨y₀, mem_filter.mpr ⟨hy₀, hA₀⟩⟩)
  obtain ⟨hyV, hAy⟩ := mem_filter.mp hy
  have hy'_lt : (V₂.filter fun y => A x' y).card < V₂.card := by
    rw [h₁ x' hx, ← h₁ x₁ hx₁]
    exact card_lt_card (filter_ssubset.mpr ⟨y₁, hy₁, by simp [hA₁]⟩)
  obtain ⟨y', hy'V, hAy'⟩ : ∃ y' ∈ V₂, A x' y' = false := by
    by_contra hcon
    push Not at hcon
    have hfull : (V₂.filter fun y => A x' y).card = V₂.card :=
      congrArg card (filter_true_of_mem fun w hw => by cases h : A x' w <;> simp_all)
    omega
  have hc1 := card_le_card (show bipTwinClass V₁ V₂ A x' ⊆ V₁.filter fun w => A w y = true from
    fun w hw => let ⟨h1, h2⟩ := mem_bipTwinClass.mp hw
      mem_filter.mpr ⟨h1, (h2 y hyV).symm.trans hAy⟩)
  have hc2 := card_le_card (show bipTwinClass V₁ V₂ A x' ⊆ V₁.filter fun w => ¬ (A w y' = true)
    from fun w hw => let ⟨h1, h2⟩ := mem_bipTwinClass.mp hw
      mem_filter.mpr ⟨h1, by rw [← h2 y' hy'V, hAy']; decide⟩)
  have hsplit := card_filter_add_card_filter_not (s := V₁) fun w => A w y' = true
  rw [h₂ y hyV] at hc1
  rw [h₂ y' hy'V] at hsplit
  omega

/-- If `V₁` is twin-free with respect to `C ∪ C'`, then with respect to at least one of `C` or
`C'`, every twin class has strictly fewer than `|V₁| / 2 + 1` points (Helfgott–Bajpai–Dona,
Exercise 5.5). -/
theorem bipTwinClass_split {V₁ : Finset X} [DecidableEq Y] {C C' : Finset Y} {A : X → Y → Bool}
    (htf : ∀ x ∈ V₁, bipTwinClass V₁ (C ∪ C') A x = {x}) :
    (∀ x ∈ V₁, 2 * (bipTwinClass V₁ C A x).card < V₁.card + 2) ∨
      (∀ x ∈ V₁, 2 * (bipTwinClass V₁ C' A x).card < V₁.card + 2) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, _, hT⟩, ⟨x', _, hT'⟩⟩ := hcon
  have hu := card_le_card (union_subset (bipTwinClass_subset V₁ C A x)
    (bipTwinClass_subset V₁ C' A x'))
  have hui := card_union_add_card_inter (bipTwinClass V₁ C A x) (bipTwinClass V₁ C' A x')
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := one_lt_card.mp (by omega :
    1 < (bipTwinClass V₁ C A x ∩ bipTwinClass V₁ C' A x').card)
  obtain ⟨⟨hz₁V, hz₁C⟩, ⟨_, hz₁C'⟩⟩ :=
    (mem_inter.mp hz₁).imp mem_bipTwinClass.mp mem_bipTwinClass.mp
  obtain ⟨⟨hz₂V, hz₂C⟩, ⟨_, hz₂C'⟩⟩ :=
    (mem_inter.mp hz₂).imp mem_bipTwinClass.mp mem_bipTwinClass.mp
  have hmem : z₂ ∈ bipTwinClass V₁ (C ∪ C') A z₁ := mem_bipTwinClass.mpr ⟨hz₂V, fun y hy =>
    (mem_union.mp hy).elim (fun h => (hz₁C y h).symm.trans (hz₂C y h))
      (fun h => (hz₁C' y h).symm.trans (hz₂C' y h))⟩
  rw [htf z₁ hz₁V, mem_singleton] at hmem
  exact hne hmem.symm

end BipartiteTwins

/-! ### Individualization and skeletons -/

section Skeletons

variable {V α : Type*} {k : ℕ}

variable (k) in
/-- Pad a list `x` of individualized points with a trailing constant `u` to form a `k`-tuple. -/
def pad1 (x : List V) (u : V) : Fin k → V :=
  fun i => if h : i.val < x.length then x[i.val] else u

variable (k) in
/-- Pad a list `x` with `u` at position `x.length` and `v` at all higher positions. -/
def pad2 (x : List V) (u v : V) : Fin k → V :=
  fun i => if h : i.val < x.length then x[i.val] else if i.val = x.length then u else v

/-- Evaluating `pad1` below `x.length`. -/
@[simp, scoped grind =]
theorem pad1_lt (x : List V) (u : V) (i : Fin k) (h : i.val < x.length) :
    pad1 k x u i = x[i.val] := by simp only [pad1, h, ↓reduceDIte]

/-- Evaluating `pad1` at or above `x.length`. -/
@[simp, scoped grind =]
theorem pad1_ge (x : List V) (u : V) (i : Fin k) (h : x.length ≤ i.val) :
    pad1 k x u i = u := by simp only [pad1, Nat.not_lt.mpr h, ↓reduceDIte]

/-- Evaluating `pad2` below `x.length`. -/
@[simp, scoped grind =]
theorem pad2_lt (x : List V) (u v : V) (i : Fin k) (h : i.val < x.length) :
    pad2 k x u v i = x[i.val] := by simp only [pad2, h, ↓reduceDIte]

/-- Evaluating `pad2` at position `x.length`. -/
@[simp, scoped grind =]
theorem pad2_eq (x : List V) (u v : V) (i : Fin k) (h : i.val = x.length) :
    pad2 k x u v i = u := by simp only [pad2, h, lt_irrefl, ↓reduceDIte, ↓reduceIte]

/-- Evaluating `pad2` strictly above `x.length`. -/
@[simp, scoped grind =]
theorem pad2_gt (x : List V) (u v : V) (i : Fin k) (h : x.length < i.val) :
    pad2 k x u v i = v := by
  simp only [pad2, Nat.not_lt.mpr h.le, Nat.ne_of_gt h, ↓reduceDIte, ↓reduceIte]

/-- The `1`-skeleton (vertex coloring) obtained by individualizing `c` at `x`. -/
def skel1 (c : (Fin k → V) → α) (x : List V) (u : V) : α := c (pad1 k x u)

/-- The `2`-skeleton (binary coloring) obtained by individualizing `c` at `x`. -/
def skel2 (c : (Fin k → V) → α) (x : List V) (u v : V) : α := c (pad2 k x u v)

/-- Unfolding `skel1`. -/
@[scoped grind =]
theorem skel1_apply (c : (Fin k → V) → α) (x : List V) (u : V) :
    skel1 c x u = c (pad1 k x u) := by rw [skel1]

/-- Unfolding `skel2`. -/
@[scoped grind =]
theorem skel2_apply (c : (Fin k → V) → α) (x : List V) (u v : V) :
    skel2 c x u v = c (pad2 k x u v) := by rw [skel2]

/-- The vertex color class of `u` in the `1`-skeleton individualized at `x`. -/
def cls1 [Fintype V] [DecidableEq α] (c : (Fin k → V) → α) (x : List V) (u : V) : Finset V :=
  univ.filter fun w => skel1 c x w = skel1 c x u

/-- Membership in an individualized `1`-skeleton color class. -/
@[simp, scoped grind =]
theorem mem_cls1 [Fintype V] [DecidableEq α] {c : (Fin k → V) → α} {x : List V} {u w : V} :
    w ∈ cls1 c x u ↔ skel1 c x w = skel1 c x u := by
  simp only [cls1, mem_filter, mem_univ, true_and]

/-- Every vertex belongs to its own individualized `1`-skeleton class. -/
@[scoped grind .]
theorem self_mem_cls1 [Fintype V] [DecidableEq α] (c : (Fin k → V) → α) (x : List V) (u : V) :
    u ∈ cls1 c x u := mem_cls1.mpr rfl

/-- The diagonal of the individualized `2`-skeleton equals the individualized `1`-skeleton. -/
@[simp, scoped grind =]
theorem skel2_self (c : (Fin k → V) → α) (x : List V) (u : V) :
    skel2 c x u u = skel1 c x u := by
  refine congrArg c (funext fun i => ?_)
  simp only [pad1, pad2]
  split_ifs <;> rfl

/-- Individualizing one additional point `z` converts `skel2 c x z` into `skel1 c (x ++ [z])`. -/
@[simp, scoped grind =]
theorem skel1_append (c : (Fin k → V) → α) (x : List V) (z u : V) :
    skel1 c (x ++ [z]) u = skel2 c x z u := by
  refine congrArg c (funext fun i => ?_)
  by_cases h : i.val < x.length
  · rw [pad1_lt _ _ _ (by simp; omega), pad2_lt _ _ _ _ h, List.getElem_append_left h]
  · by_cases h' : i.val = x.length
    · rw [pad1_lt _ _ _ (by simp; omega), pad2_eq _ _ _ _ h']; simp [h']
    · rw [pad1_ge _ _ _ (by simp; omega), pad2_gt _ _ _ _ (by omega)]

/-- Individualizing `skel1` is equivariant under vertex permutations. -/
theorem skel1_relabel (c : (Fin k → V) → α) (π : Equiv.Perm V) (x : List V) (u : V) :
    skel1 (fun y => c (⇑π.symm ∘ y)) (x.map π) (π u) = skel1 c x u := by
  refine congrArg c (funext fun i => ?_)
  by_cases h : i.val < x.length
  · rw [comp_apply, pad1_lt _ _ _ (by simpa using h), pad1_lt _ _ _ h, List.getElem_map,
      π.symm_apply_apply]
  · rw [comp_apply, pad1_ge _ _ _ (by simpa using Nat.le_of_not_lt h),
      pad1_ge _ _ _ (Nat.le_of_not_lt h), π.symm_apply_apply]

/-- Individualizing `skel2` is equivariant under vertex permutations. -/
theorem skel2_relabel (c : (Fin k → V) → α) (π : Equiv.Perm V) (x : List V) (u v : V) :
    skel2 (fun y => c (⇑π.symm ∘ y)) (x.map π) (π u) (π v) = skel2 c x u v := by
  refine congrArg c (funext fun i => ?_)
  by_cases h : i.val < x.length
  · rw [comp_apply, pad2_lt _ _ _ _ (by simpa using h), pad2_lt _ _ _ _ h, List.getElem_map,
      π.symm_apply_apply]
  · by_cases h' : i.val = x.length
    · rw [comp_apply, pad2_eq _ _ _ _ (by simpa using h'), pad2_eq _ _ _ _ h', π.symm_apply_apply]
    · rw [comp_apply, pad2_gt _ _ _ _ (by simp; omega), pad2_gt _ _ _ _ (by omega),
        π.symm_apply_apply]

private def selPos (L : ℕ) (p q : Fin k) : Fin k → Fin k :=
  fun i => if i.val < L then i else if i.val = L then p else q

private theorem comp_selPos {x : List V} {w : Fin k → V}
    (hw : ∀ (i : Fin k) (h : i.val < x.length), w i = x[i.val]) (p q : Fin k) :
    w ∘ selPos x.length p q = pad2 k x (w p) (w q) := by
  funext i
  by_cases h : i.val < x.length
  · simp [selPos, h, hw i h]
  · by_cases h' : i.val = x.length
    · simp [selPos, h']
    · simp only [comp_apply, selPos, h, h', ↓reduceIte, pad2_gt x (w p) (w q) i (by omega)]

/-- The individualized `2`-skeleton of a `k`-ary coherent configuration is a classical coherent
configuration whenever `x.length + 2 ≤ k` (Helfgott–Bajpai–Dona, Exercises 2.11 and 2.13). -/
theorem isCoherent2_skel2 [Finite V] {c : (Fin k → V) → α} (hc : IsCoherent c) {x : List V}
    (hx : x.length + 2 ≤ k) : IsCoherent2 (skel2 c x) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let pL : Fin k := ⟨x.length, by omega⟩
  let pL1 : Fin k := ⟨x.length + 1, by omega⟩
  have h0 (u v : V) : pad2 k x u v pL = u := pad2_eq x u v pL rfl
  have h1 (u v : V) : pad2 k x u v pL1 = v := pad2_gt x u v pL1 (Nat.lt_succ_self _)
  have hsel (u v : V) (p q : Fin k) :
      pad2 k x u v ∘ selPos x.length p q = pad2 k x (pad2 k x u v p) (pad2 k x u v q) :=
    comp_selPos (pad2_lt x u v) p q
  refine IsCoherent2.of_card_filter
    (fun {u v u' v'} h => by simpa only [h0, h1] using hc.eq_iff h pL pL1)
    (fun {u v u' v'} h => by
      simpa only [skel2, hsel, h0, h1] using hc.comp h (selPos x.length pL1 pL))
    (fun {u v u' v'} h => by
      simpa only [skel2, hsel, h0] using hc.comp h (selPos x.length pL pL))
    (fun {u v u' v'} h => by
      simpa only [skel2, hsel, h1] using hc.comp h (selPos x.length pL1 pL1))
    fun {u v u' v'} h r s => ?_
  have hupd0 (a d z : V) : pad2 k x z d = update (pad2 k x a d) pL z := funext fun i => by
    by_cases hi : i = pL
    · subst hi; rw [update_self, h0]
    · rw [update_of_ne hi]
      by_cases hlt : i.val < x.length
      · rw [pad2_lt _ _ _ _ hlt, pad2_lt _ _ _ _ hlt]
      · have hi' : i.val ≠ x.length := fun e => hi (Fin.ext e)
        rw [pad2_gt _ _ _ _ (by omega), pad2_gt _ _ _ _ (by omega)]
  have hupd1 (a d z : V) :
      pad2 k x a z = update (pad2 k x a d) pL1 z ∘ selPos x.length pL pL1 := by
    have hne : pL ≠ pL1 := fun e => by have := congrArg Fin.val e; dsimp [pL, pL1] at this; omega
    rw [comp_selPos (fun i hi => by
      have hi' : i ≠ pL1 := fun e => by have := congrArg Fin.val e; dsimp [pL1] at this; omega
      rw [update_of_ne hi', pad2_lt x a d i hi]) pL pL1, update_of_ne hne, update_self, h0]
  let P : (Fin k → α) → Prop := fun w =>
    (∃ t, c t = w pL1 ∧ c (t ∘ selPos x.length pL pL1) = r) ∧ w pL = s
  have key (a d z : V) :
      (skel2 c x a z = r ∧ skel2 c x z d = s) ↔ P (cvec c (pad2 k x a d) z) := by
    simp only [skel2, P, cvec]
    rw [hupd0 a d z, hupd1 a d z]
    exact ⟨fun ⟨h1', h2'⟩ => ⟨⟨_, rfl, h1'⟩, h2'⟩,
      fun ⟨⟨_, ht, ht'⟩, h2'⟩ => ⟨(hc.comp ht _).symm.trans ht', h2'⟩⟩
  rw [filter_congr fun z _ => key u v z, filter_congr fun z _ => key u' v' z]
  exact hc.card_filter_pred h P

end Skeletons

/-! ### Classical coherent configurations on finite subsets and color components -/

section OnFinset

variable {R α : Type*}

/-- A binary coloring `c` is a classical coherent configuration on a finite subset `S` if its
restriction to the subtype `↥S` satisfies `IsCoherent2`. -/
def IsCoh2On (S : Finset R) (c : R → R → α) : Prop :=
  IsCoherent2 fun x y : S => c x y

/-- Characterization of `IsCoh2On`. -/
theorem isCoh2On_iff {S : Finset R} {c : R → R → α} :
    IsCoh2On S c ↔ IsCoherent2 fun x y : S => c x y := by rw [IsCoh2On]

/-- All points of `S` share a single diagonal vertex color. -/
def IsHomog (S : Finset R) (c : R → R → α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, c x x = c y y

/-- Characterization of `IsHomog`. -/
theorem isHomog_iff {S : Finset R} {c : R → R → α} :
    IsHomog S c ↔ ∀ x ∈ S, ∀ y ∈ S, c x x = c y y := by rw [IsHomog]

/-- The set of off-diagonal pair colors occurring on `S`. -/
def offCols [DecidableEq R] [DecidableEq α] (S : Finset R) (c : R → R → α) : Finset α :=
  ((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => c p.1 p.2

/-- Membership in `offCols S c`. -/
@[simp, scoped grind =]
theorem mem_offCols [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α} {r : α} :
    r ∈ offCols S c ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ c u v = r := by
  simp only [offCols, mem_image, mem_filter, mem_product, Prod.exists]
  exact ⟨fun ⟨u, v, ⟨⟨hu, hv⟩, hne⟩, heq⟩ => ⟨u, hu, v, hv, hne, heq⟩,
    fun ⟨u, hu, v, hv, hne, heq⟩ => ⟨u, v, ⟨⟨hu, hv⟩, hne⟩, heq⟩⟩

/-- Undirected adjacency in color `r` within `S`. -/
def ColorAdj (S : Finset R) (c : R → R → α) (r : α) (x y : R) : Prop :=
  x ∈ S ∧ y ∈ S ∧ (c x y = r ∨ c y x = r)

/-- Unfolding `ColorAdj`. -/
@[simp, scoped grind =]
theorem colorAdj_iff {S : Finset R} {c : R → R → α} {r : α} {x y : R} :
    ColorAdj S c r x y ↔ x ∈ S ∧ y ∈ S ∧ (c x y = r ∨ c y x = r) := by rw [ColorAdj]

/-- `ColorAdj` is symmetric. -/
theorem ColorAdj.symm {S : Finset R} {c : R → R → α} {r : α} {x y : R}
    (h : ColorAdj S c r x y) : ColorAdj S c r y x :=
  let ⟨hx, hy, hxy⟩ := colorAdj_iff.mp h
  colorAdj_iff.mpr ⟨hy, hx, hxy.symm⟩

/-- Reachability under `ColorAdj` is symmetric. -/
theorem reflTransGen_colorAdj_symm {S : Finset R} {c : R → R → α} {r : α} {x y : R}
    (h : Relation.ReflTransGen (ColorAdj S c r) x y) :
    Relation.ReflTransGen (ColorAdj S c r) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact .head hab.symm ih

private def compStep [DecidableEq R] [DecidableEq α] (S : Finset R) (c : R → R → α) (r : α)
    (T : Finset R) : Finset R :=
  T ∪ S.filter fun y => ∃ x ∈ T, c x y = r ∨ c y x = r

/-- The connected component of `x` in the undirected color-`r` graph on `S` (empty if `x ∉ S`). -/
def colorComp [DecidableEq R] [DecidableEq α] (S : Finset R) (c : R → R → α) (r : α) (x : R) :
    Finset R :=
  (compStep S c r)^[S.card] (if x ∈ S then {x} else ∅)

private theorem iterate_compStep_subset [DecidableEq R] [DecidableEq α] {S : Finset R}
    {c : R → R → α} {r : α} (x : R) (n : ℕ) :
    (compStep S c r)^[n] (if x ∈ S then {x} else ∅) ⊆ S := by
  induction n with
  | zero => split_ifs with hx <;> simp [hx]
  | succ n ih => rw [iterate_succ_apply']; exact union_subset ih (filter_subset _ _)

private theorem reach_of_mem_iterate_compStep [DecidableEq R] [DecidableEq α] {S : Finset R}
    {c : R → R → α} {r : α} (x : R) (n : ℕ) :
    ∀ y ∈ (compStep S c r)^[n] (if x ∈ S then {x} else ∅),
      x ∈ S ∧ Relation.ReflTransGen (ColorAdj S c r) x y := by
  induction n with
  | zero =>
    intro y hy
    simp only [iterate_zero, id] at hy
    split_ifs at hy with hx
    · rw [mem_singleton.mp hy]; exact ⟨hx, .refl⟩
    · exact absurd hy (notMem_empty _)
  | succ n ih =>
    intro y hy
    rw [iterate_succ_apply'] at hy
    rcases mem_union.mp hy with hy | hy
    · exact ih y hy
    · obtain ⟨hyS, z, hz, hzy⟩ := mem_filter.mp hy
      obtain ⟨hx, hxz⟩ := ih z hz
      exact ⟨hx, hxz.tail (colorAdj_iff.mpr ⟨iterate_compStep_subset x n hz, hyS, hzy⟩)⟩

private theorem compStep_colorComp [DecidableEq R] [DecidableEq α] {S : Finset R}
    {c : R → R → α} {r : α} (x : R) :
    compStep S c r (colorComp S c r x) = colorComp S c r x := by
  have hex : ∃ m ≤ S.card,
      compStep S c r ((compStep S c r)^[m] (if x ∈ S then {x} else ∅)) =
        (compStep S c r)^[m] (if x ∈ S then {x} else ∅) := by
    by_contra hne
    push Not at hne
    have hgrow : ∀ n ≤ S.card + 1,
        n ≤ ((compStep S c r)^[n] (if x ∈ S then {x} else ∅)).card := fun n => by
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have hss : (compStep S c r)^[n] (if x ∈ S then {x} else ∅) ⊂
            (compStep S c r)^[n + 1] (if x ∈ S then {x} else ∅) := by
          rw [iterate_succ_apply']
          exact ssubset_of_subset_of_ne subset_union_left (hne n (by omega)).symm
        have := card_lt_card hss
        omega
    have h1 := hgrow (S.card + 1) le_rfl
    have h2 := card_le_card (iterate_compStep_subset (S := S) (c := c) (r := r) x (S.card + 1))
    omega
  obtain ⟨m, hm, hfix⟩ := hex
  have e : colorComp S c r x =
      (compStep S c r)^[S.card - m] ((compStep S c r)^[m] (if x ∈ S then {x} else ∅)) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hm]; rfl
  rw [e, iterate_fixed hfix, hfix]

/-- Membership in `colorComp S c r x` characterizes reachability in the color-`r` graph on `S`. -/
theorem mem_colorComp [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α} {r : α}
    {x y : R} : y ∈ colorComp S c r x ↔ x ∈ S ∧ Relation.ReflTransGen (ColorAdj S c r) x y := by
  refine ⟨reach_of_mem_iterate_compStep x S.card y, fun h => ?_⟩
  obtain ⟨hx, hxy⟩ := h
  have hsub : ∀ n, (if x ∈ S then {x} else ∅) ⊆
      (compStep S c r)^[n] (if x ∈ S then {x} else ∅) :=
    Nat.rec (Subset.refl _) fun _ ih => by
      rw [iterate_succ_apply']
      exact ih.trans subset_union_left
  induction hxy with
  | refl => exact hsub S.card (by simp [hx])
  | tail _ hab ih =>
    obtain ⟨_, hyS, hcol⟩ := colorAdj_iff.mp hab
    rw [← compStep_colorComp x]
    exact mem_union_right _ (mem_filter.mpr ⟨hyS, _, ih, hcol⟩)

/-- Every color component is a subset of `S`. -/
theorem colorComp_subset [DecidableEq R] [DecidableEq α] (S : Finset R) (c : R → R → α)
    (r : α) (x : R) : colorComp S c r x ⊆ S := iterate_compStep_subset x S.card

/-- The cardinality of a color component is at most `S.card`. -/
theorem card_colorComp_le [DecidableEq R] [DecidableEq α] (S : Finset R) (c : R → R → α)
    (r : α) (x : R) : (colorComp S c r x).card ≤ S.card := card_le_card (colorComp_subset S c r x)

scoped grind_pattern card_colorComp_le => (colorComp S c r x).card

/-- Every point of `S` belongs to its own color component. -/
@[simp, scoped grind .]
theorem self_mem_colorComp [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α}
    {r : α} {x : R} (hx : x ∈ S) : x ∈ colorComp S c r x := mem_colorComp.mpr ⟨hx, .refl⟩

/-- Points in the same color component determine the same component. -/
theorem colorComp_eq_of_mem [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α}
    {r : α} {x y : R} (hy : y ∈ colorComp S c r x) : colorComp S c r y = colorComp S c r x := by
  obtain ⟨hx, hxy⟩ := mem_colorComp.mp hy
  have hyS := colorComp_subset S c r x hy
  refine Finset.ext fun z => ?_
  rw [mem_colorComp, mem_colorComp]
  exact ⟨fun ⟨_, hyz⟩ => ⟨hx, hxy.trans hyz⟩,
    fun ⟨_, hxz⟩ => ⟨hyS, (reflTransGen_colorAdj_symm hxy).trans hxz⟩⟩

/-- A classical configuration on `S` is **primitive** (Helfgott–Bajpai–Dona, Definition 2.14) if
it is homogeneous and every off-diagonal color graph on `S` is connected. -/
structure IsPrimitive (S : Finset R) (c : R → R → α) : Prop where
  /-- All points of `S` share a single vertex color. -/
  homog : IsHomog S c
  /-- Every off-diagonal color graph is connected on `S`. -/
  connected : ∀ {u v : R}, u ∈ S → v ∈ S → u ≠ v →
    ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (ColorAdj S c (c u v)) x y

/-- Characterization of `IsPrimitive` in terms of `offCols`. -/
theorem isPrimitive_iff_offCols [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α} :
    IsPrimitive S c ↔
      IsHomog S c ∧
        ∀ r ∈ offCols S c, ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (ColorAdj S c r) x y := by
  refine ⟨fun h => ⟨h.homog, fun r hr => ?_⟩, fun ⟨hh, hc⟩ => ⟨hh, fun hu hv hne => ?_⟩⟩
  · obtain ⟨u, hu, v, hv, hne, rfl⟩ := mem_offCols.mp hr
    exact h.connected hu hv hne
  · exact hc (c _ _) (mem_offCols.mpr ⟨_, hu, _, hv, hne, rfl⟩)

/-- A classical configuration on `S` is **uniprimitive** if it is primitive and not a clique. -/
structure IsUniprimitive (S : Finset R) (c : R → R → α) : Prop extends IsPrimitive S c where
  /-- Not all off-diagonal pairs share a single color. -/
  not_isClique : ¬ IsClique c S

private theorem card_univ_filter_val (S : Finset R) (Q : R → Prop) [DecidablePred Q] :
    ((univ : Finset S).filter fun z => Q z.val).card = (S.filter Q).card :=
  card_bij (fun z _ => z.val)
    (fun z hz => mem_filter.mpr ⟨z.property, (mem_filter.mp hz).2⟩)
    (fun _ _ _ _ e => Subtype.ext e)
    (fun w hw =>
      ⟨⟨w, (mem_filter.mp hw).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)

/-- Endpoint equality is determined by pair color in `IsCoh2On`. -/
theorem IsCoh2On.diag_iff {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) {x y x' y' : R}
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) (h : c x y = c x' y') :
    x = y ↔ x' = y' := by
  simpa only [Subtype.mk.injEq] using (isCoh2On_iff.mp hc).diag_iff
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x', hx'⟩) (y' := ⟨y', hy'⟩) h

/-- Transposed pair colors agree for same-color pairs in `IsCoh2On`. -/
theorem IsCoh2On.transpose_eq {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) {x y x' y' : R}
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) (h : c x y = c x' y') :
    c y x = c y' x' :=
  (isCoh2On_iff.mp hc).transpose_eq
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x', hx'⟩) (y' := ⟨y', hy'⟩) h

/-- Left diagonal colors agree for same-color pairs in `IsCoh2On`. -/
theorem IsCoh2On.left_diag_eq {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) {x y x' y' : R}
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) (h : c x y = c x' y') :
    c x x = c x' x' :=
  (isCoh2On_iff.mp hc).left_diag_eq
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x', hx'⟩) (y' := ⟨y', hy'⟩) h

/-- Right diagonal colors agree for same-color pairs in `IsCoh2On`. -/
theorem IsCoh2On.right_diag_eq {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) {x y x' y' : R}
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) (h : c x y = c x' y') :
    c y y = c y' y' :=
  (isCoh2On_iff.mp hc).right_diag_eq
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x', hx'⟩) (y' := ⟨y', hy'⟩) h

/-- Predicate counting on `S` depends only on the pair color. -/
theorem IsCoh2On.card_filter_pred {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c)
    {x y x' y' : R} (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S)
    (h : c x y = c x' y') (P : α → α → Prop) [DecidableRel P] :
    (S.filter fun z => P (c x z) (c z y)).card = (S.filter fun z => P (c x' z) (c z y')).card := by
  rw [← card_univ_filter_val S (fun z => P (c x z) (c z y)),
    ← card_univ_filter_val S (fun z => P (c x' z) (c z y'))]
  exact (isCoh2On_iff.mp hc).card_filter_pred
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x', hx'⟩) (y' := ⟨y', hy'⟩) h P

/-- A classical coherent configuration on `R` is coherent on `Finset.univ`. -/
theorem IsCoherent2.isCoh2On_univ [Fintype R] {c : R → R → α} (hc : IsCoherent2 c) :
    IsCoh2On (univ : Finset R) c :=
  isCoh2On_iff.mpr (hc.comp_equiv (Equiv.subtypeUnivEquiv mem_univ))

/-- Restricting a classical coherent configuration on `S` to any union of vertex fibers preserves
coherence (Helfgott–Bajpai–Dona, Exercise 2.12). -/
theorem IsCoh2On.subset {S T : Finset R} {c : R → R → α} (hc : IsCoh2On S c) (hTS : T ⊆ S)
    (hT : ∀ x ∈ T, ∀ y ∈ S, c x x = c y y → y ∈ T) : IsCoh2On T c := by
  classical
  refine isCoh2On_iff.mpr <| IsCoherent2.of_card_filter
    (fun {a b a' b'} h => by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact hc.diag_iff (hTS a.property) (hTS b.property) (hTS a'.property) (hTS b'.property) h)
    (fun {a b a' b'} h =>
      hc.transpose_eq (hTS a.property) (hTS b.property) (hTS a'.property) (hTS b'.property) h)
    (fun {a b a' b'} h =>
      hc.left_diag_eq (hTS a.property) (hTS b.property) (hTS a'.property) (hTS b'.property) h)
    (fun {a b a' b'} h =>
      hc.right_diag_eq (hTS a.property) (hTS b.property) (hTS a'.property) (hTS b'.property) h)
    fun {a b a' b'} h r s => ?_
  have key (p q : T) : (univ.filter fun z : T => c p z = r ∧ c z q = s).card =
      (S.filter fun z => (c p z = r ∧ c z q = s) ∧ ∃ u ∈ S, ∃ w ∈ T, c u w = c p z).card := by
    rw [card_univ_filter_val T (fun z => c p z = r ∧ c z q = s)]
    refine congrArg card <| Finset.ext fun z => ?_
    simp only [mem_filter]
    exact ⟨fun ⟨hz, h'⟩ => ⟨hTS hz, h', p, hTS p.property, z, hz, rfl⟩,
      fun ⟨hz, h', u, hu, w, hw, e⟩ =>
        ⟨hT w hw z hz (hc.right_diag_eq hu (hTS hw) (hTS p.property) hz e), h'⟩⟩
  exact (key a b).trans ((hc.card_filter_pred (hTS a.property) (hTS b.property) (hTS a'.property)
    (hTS b'.property) h (fun α' β' => (α' = r ∧ β' = s) ∧ ∃ u ∈ S, ∃ w ∈ T, c u w = α')).trans
    (key a' b').symm)

/-- Restricting a classical coherent configuration to a vertex fiber produces a classical coherent
configuration (Helfgott–Bajpai–Dona, Exercise 2.12). -/
theorem isCoherent2_restrict {V : Type*} [Finite V] {c : V → V → α} (hc : IsCoherent2 c) (κ : α) :
    IsCoherent2 (fun u v : {w : V // c w w = κ} => c u v) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfib := hc.isCoh2On_univ.subset (subset_univ (fiber c κ)) fun _ hx _ _ e =>
    mem_fiber.mpr (e.symm.trans (mem_fiber.mp hx))
  exact (isCoh2On_iff.mp hfib).comp_equiv (Equiv.subtypeEquivRight fun _ => mem_fiber.symm)

/-- Transporting a witness point along two same-color pairs in `IsCoh2On`. -/
theorem IsCoh2On.transport {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) {x y x' y' w : R}
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) (h : c x y = c x' y')
    (hw : w ∈ S) : ∃ w' ∈ S, c x' w' = c x w ∧ c w' y' = c w y := by
  classical
  have e := hc.card_filter_pred hx hy hx' hy' h (fun a b => a = c x w ∧ b = c w y)
  have hpos : 0 < (S.filter fun z => c x' z = c x w ∧ c z y' = c w y).card :=
    e ▸ card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, rfl, rfl⟩⟩
  obtain ⟨w', hw'⟩ := card_pos.mp hpos
  exact ⟨w', (mem_filter.mp hw').1, (mem_filter.mp hw').2⟩

end OnFinset

/-! ### Boundary witnesses (`n = 0`, `n = 1`, `K_3`, and non-coherent `P_3`) -/

section Witnesses

private example :
    IsCoherent2 (fun _ _ : Fin 0 => (0 : ℕ)) ∧
      IsPrimitive (univ : Finset (Fin 0)) (fun _ _ => (0 : ℕ)) ∧
      ¬ IsUniprimitive (univ : Finset (Fin 0)) (fun _ _ => (0 : ℕ)) :=
  ⟨⟨fun {x} => x.elim0, fun {x} => x.elim0, fun {x} => x.elim0, fun {x} => x.elim0,
      fun {x} => x.elim0⟩,
    ⟨isHomog_iff.mpr fun x => x.elim0, fun {u} => u.elim0⟩,
    fun h => h.not_isClique (isClique_iff.mpr fun u => u.elim0)⟩

private example :
    IsCoherent2 (fun _ _ : Fin 1 => (0 : ℕ)) ∧
      IsPrimitive (univ : Finset (Fin 1)) (fun _ _ => (0 : ℕ)) ∧
      IsClique (fun _ _ : Fin 1 => (0 : ℕ)) univ :=
  ⟨⟨fun _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
    ⟨isHomog_iff.mpr fun _ _ _ _ => rfl, fun {u v} _ _ hne => absurd (Subsingleton.elim u v) hne⟩,
    isClique_iff.mpr fun u _ v _ _ _ _ _ huv => absurd (Subsingleton.elim u v) huv⟩

private example :
    let c : Fin 3 → Fin 3 → ℕ := fun x y => if x = y then 0 else 1
    IsCoherent2 c ∧ IsPrimitive (univ : Finset (Fin 3)) c ∧ IsClique c univ ∧
      ∀ u v : Fin 3, IsTwin2 c u v := by
  intro c
  have hdiag {x y x' y' : Fin 3} (h : c x y = c x' y') : x = y ↔ x' = y' := by
    simp only [c] at h
    split_ifs at h with h1 h2 <;> simp_all
  refine ⟨IsCoherent2.of_card_filter hdiag (fun {x y x' y'} h => by
      simp only [c, eq_comm (a := y), eq_comm (a := y')]
      exact h)
    (fun _ => by simp [c]) (fun _ => by simp [c]) fun {x y x' y'} h r s => ?_, ?_, ?_, ?_⟩
  · have htr : ∃ π : Equiv.Perm (Fin 3), π x = x' ∧ π y = y' := by
      by_cases hxy : x = y
      · subst hxy
        have hxy' : x' = y' := (hdiag h).mp rfl
        subst hxy'
        exact ⟨Equiv.swap x x', Equiv.swap_apply_left x x', Equiv.swap_apply_left x x'⟩
      · have hxy' : x' ≠ y' := fun e => hxy ((hdiag h).mpr e)
        let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap x x'
        let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap (σ₁ y) y'
        refine ⟨σ₂ * σ₁, ?_, Equiv.swap_apply_left _ _⟩
        have h1 : σ₁ y ≠ x' := fun e =>
          hxy (σ₁.injective ((Equiv.swap_apply_left x x').trans e.symm))
        change σ₂ (σ₁ x) = x'
        rw [Equiv.swap_apply_left x x', Equiv.swap_apply_of_ne_of_ne h1.symm hxy']
    obtain ⟨π, rfl, rfl⟩ := htr
    exact card_equiv π fun z => by
      simp only [c, mem_filter, mem_univ, true_and, π.injective.eq_iff]
  · refine ⟨isHomog_iff.mpr fun _ _ _ _ => by simp [c], fun {u v} _ _ hne x _ y _ => ?_⟩
    by_cases hxy : x = y
    · exact hxy ▸ .refl
    · exact .single (colorAdj_iff.mpr ⟨mem_univ x, mem_univ y, Or.inl (by simp [c, hne, hxy])⟩)
  · exact isClique_iff.mpr fun u _ v _ u' _ v' _ huv hu'v' => by simp [c, huv, hu'v']
  · exact fun u v => isTwin2_iff.mpr fun x y => by simp only [c, EmbeddingLike.apply_eq_iff_eq]

private example :
    let c : Fin 3 → Fin 3 → ℕ := fun x y =>
      if x = y then 0 else if (x = 1 ∨ y = 1) then 1 else 2
    ¬ IsCoherent2 c := by
  intro c hc
  have h := hc.card_filter_inter_eq (x := (0 : Fin 3)) (y := 0) (x' := 1) (y' := 1)
    (by decide) 1 1
  have h0 : (univ.filter fun z : Fin 3 => c 0 z = 1 ∧ c z 0 = 1).card = 1 := by decide
  have h1 : (univ.filter fun z : Fin 3 => c 1 z = 1 ∧ c z 1 = 1).card = 2 := by decide
  omega

end Witnesses

end Cslib.Combinatorics.CoherentConfig
