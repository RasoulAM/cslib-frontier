/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SplitOrJohnson.ChoiceTree

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coherent Split-or-Johnson

Formalizes the canonical (permutation-equivariant) combinatorial core of **Coherent
Split-or-Johnson** (Helfgott-Bajpai-Dona, Proposition 5.8, incorporating Babai's January 2017 UPCC
fix; [Babai2017GraphIsomorphism]; the `|C₁|^{O(1)}` polynomial-time algorithm and certification are
not part of this module and are deferred to the downstream Babai algorithmic track).

Given two homogeneous fibers `C₁` and `C₂` of a classical coherent configuration on `C₁ ∪ C₂` where
the cross-coloring is nonconstant and `C₂` is not a clique, `cohSoj C₁ C₂ c` constructs a canonical
choice tree branching on at most `|C₂|` vertices whose leaves are either admissible colored
`|C₁|/2`-partitions of `C₁` or reduced bipartite graphs `(W₁, W₂; A)` with `|W₂| ≤ |C₂|/2` and
half-size twin classes.

## Main definitions

* `CohOut`: output union (colored partition or reduced bipartite graph) with `Equiv.Perm` action.
* `bipEdge`, `disconn`, `cohSoj`: Coherent Split-or-Johnson choice-tree procedure.
* `CohValid`, `CohHyp`: leaf validity contract and bundled coherent-configuration hypotheses.

## Main results

* `count_cohSoj_le`, `cohSoj_bip_subset`: unconditional path-count bound `max 1 |C₂|` and
  bipartite-leaf containment.
* `exists_small_offCol`: existence of an off-diagonal color with out-valency strictly below `|S|/2`
  in any homogeneous non-clique coherent configuration over any color type `[DecidableEq α]`.
* `coherent_split_or_johnson`: **Coherent Split-or-Johnson** (combinatorial core: liveness, path
  count `≤ |C₂|`, and leaf validity `CohValid`).
* `cohSoj_relabel`: exact `Equiv.Perm` permutation equivariance as a literal choice-tree equality.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [CoherentDef.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/CoherentDef.lean),
  [CoherentSpec.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/CoherentSpec.lean),
  and
  [Relabel.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Relabel.lean).
  Modified per Apache-2.0 Section 4(b): reused `ColoredPartition`, `IsColoredPartition`,
  `ColoredPartition.ofColoring`, `ColoredPartition.ofColorComp`,
  `ColoredPartition.ofColoring_relabel`, `ColoredPartition.ofColorComp_relabel`, `bipTwinClass`,
  `two_mul_card_bipTwinClass_le`, `colorComp`, `colorComp_relabel`, `IsCoh2On`, and
  `IsCoh2On.interNum_eq` directly from `CoherentConfig`; routed the `CohOut` bipartite action
  through polymorphic `relab2`; generalized `exists_small_offCol` and internal color-component
  helpers to arbitrary color types `[DecidableEq α]`; kept `cohSoj` non-exposed while proving
  permutation equivariance `cohSoj_relabel` directly in-module; and added a concrete
  `Fin 6 ⊕ Fin 3` witness exercising `coherent_split_or_johnson` and `cohSoj_relabel`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Definition 4.0.4, Definition 5.1.1, and the January 2017 UPCC fix.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2 (Proposition 5.8, footnote 17).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SplitOrJohnson

open Finset Pointwise Cslib.Combinatorics.CoherentConfig Cslib.ForMathlib.SimpleGraph

/-! ### Coherent Split-or-Johnson procedure and contract -/

section CoherentSoJ

variable {R : Type*} [DecidableEq R]

/-- Outputs of Coherent Split-or-Johnson: either a colored `|C₁|/2`-partition of `C₁`, or a
bipartite graph `(W₁, W₂; A)` with ideal-point cells `W₂` on at most `|C₂|/2` blocks. -/
inductive CohOut (R : Type*) where
  /-- Admissible colored `|C₁|/2`-partition of `C₁`. -/
  | part : ColoredPartition R ℕ → CohOut R
  /-- Reduced bipartite graph `(W₁, W₂; A)` with `|W₂| ≤ |C₂|/2` and half-size twin bound. -/
  | bip : Finset R → Finset (Finset R) → (R → Finset R → Bool) → CohOut R

/-- `Equiv.Perm R` acts on `CohOut R`. -/
instance : MulAction (Equiv.Perm R) (CohOut R) where
  smul σ
    | .part p => .part (σ • p)
    | .bip W₁ W₂ A => .bip (σ • W₁) (σ • W₂) (relab2 σ A)
  one_smul o := by
    cases o with
    | part p => exact congrArg CohOut.part (one_smul _ p)
    | bip W₁ W₂ A =>
      change CohOut.bip _ _ _ = _
      simp only [one_smul, relab2_one]
  mul_smul σ τ o := by
    cases o with
    | part p => exact congrArg CohOut.part (mul_smul σ τ p)
    | bip W₁ W₂ A =>
      change CohOut.bip _ _ _ = CohOut.bip (σ • τ • W₁) (σ • τ • W₂) (relab2 σ (relab2 τ A))
      simp only [mul_smul, relab2_mul]

/-- Action of `Equiv.Perm R` on a `CohOut.part` value. -/
@[simp, scoped grind =] theorem CohOut.smul_part (σ : Equiv.Perm R) (p : ColoredPartition R ℕ) :
    σ • CohOut.part p = CohOut.part (σ • p) := rfl

/-- Action of `Equiv.Perm R` on a `CohOut.bip` value. -/
@[simp, scoped grind =] theorem CohOut.smul_bip (σ : Equiv.Perm R) (W₁ : Finset R)
    (W₂ : Finset (Finset R)) (A : R → Finset R → Bool) :
    σ • CohOut.bip W₁ W₂ A = CohOut.bip (σ • W₁) (σ • W₂) (relab2 σ A) := rfl

/-- Color-`g` edge predicate from a vertex `x` to a cell `B`. -/
def bipEdge (c : R → R → ℕ) (g : ℕ) (x : R) (B : Finset R) : Bool :=
  decide (∃ y ∈ B, c x y = g)

omit [DecidableEq R] in
/-- Characterization of `bipEdge c g x B = true`. -/
@[simp, scoped grind =] theorem bipEdge_eq_true (c : R → R → ℕ) (g : ℕ) (x : R) (B : Finset R) :
    bipEdge c g x B = true ↔ ∃ y ∈ B, c x y = g := by
  simp only [bipEdge, decide_eq_true_eq]

/-- Off-diagonal colors of `c` on `S` whose undirected color graph is disconnected. -/
def disconn (S : Finset R) (c : R → R → ℕ) : Finset ℕ :=
  (offCols S c).filter fun r => ∃ x ∈ S, colorComp S c r x ≠ S

/-- Membership in `disconn S c`. -/
@[simp, scoped grind =] theorem mem_disconn {S : Finset R} {c : R → R → ℕ} {r : ℕ} :
    r ∈ disconn S c ↔ r ∈ offCols S c ∧ ∃ x ∈ S, colorComp S c r x ≠ S := by
  simp only [disconn, mem_filter]

/-- **Coherent Split-or-Johnson** (combinatorial core of Helfgott-Bajpai-Dona, Proposition 5.8,
incorporating Babai's January 2017 UPCC fix): branches on at most one point `y ∈ C₂` to produce
either a colored `|C₁|/2`-partition of `C₁` or a reduced bipartite graph on at most `|C₂|/2`
cells. -/
def cohSoj (C₁ C₂ : Finset R) (c : R → R → ℕ) : ChoiceTree R (Option (CohOut R)) :=
  if h₁ : (disconn C₁ c).Nonempty then
    .leaf (some (.part (ColoredPartition.ofColorComp C₁ C₁ c ((disconn C₁ c).min' h₁) fun _ => 0)))
  else
    let cols := (C₁ ×ˢ C₂).image fun p => c p.1 p.2
    if h₂ : (disconn C₂ c).Nonempty then
      let red := (disconn C₂ c).min' h₂
      let big := cols.filter fun k =>
        ∃ w ∈ C₂, C₁.card < 2 * (C₁.filter fun x => c x w = k).card
      if hv : big.Nonempty then
        let violet := big.min' hv
        let good := (C₂.image (colorComp C₂ c red)).filter fun B =>
          ∀ x ∈ C₁, 2 * (bipTwinClass C₁ B (fun x y => decide (c x y = violet)) x).card ≤ C₁.card
        if good.Nonempty then
          .node (C₂.filter fun y => colorComp C₂ c red y ∈ good) fun y =>
            .leaf (some (.bip C₁ ((colorComp C₂ c red y).image singleton) (bipEdge c violet)))
        else if hg : (cols.erase violet).Nonempty then
          .leaf (some (.bip C₁ (C₂.image (colorComp C₂ c red))
            (bipEdge c ((cols.erase violet).min' hg))))
        else .leaf none
      else
        .node C₂ fun w => .leaf (some (.part (ColoredPartition.ofColoring C₁ fun x => c x w)))
    else
      .node C₂ fun y =>
        let big := cols.filter fun k => C₁.card < 2 * (C₁.filter fun x => c x y = k).card
        if hv : big.Nonempty then
          let violet := big.min' hv
          let blues := (offCols C₂ c).filter fun b =>
            0 < (C₂.filter fun z => c y z = b).card ∧
              2 * (C₂.filter fun z => c y z = b).card < C₂.card
          if hb : blues.Nonempty then
            .leaf (some (.bip (C₁.filter fun x => c x y = violet)
              ((C₂.filter fun z => c y z = blues.min' hb).image singleton) (bipEdge c violet)))
          else .leaf none
        else .leaf (some (.part (ColoredPartition.ofColoring C₁ fun x => c x y)))

/-- Validity contract for a leaf of `cohSoj C₁ C₂ c`. -/
@[expose] def CohValid (C₁ C₂ : Finset R) : Option (CohOut R) → Prop
  | some (.part p) => IsColoredPartition C₁ (C₁.card / 2) p
  | some (.bip W₁ W₂ A) =>
      W₁ ⊆ C₁ ∧ C₁.card ≤ 2 * W₁.card ∧ (∀ B ∈ W₂, B.Nonempty ∧ B ⊆ C₂) ∧
        (∀ B ∈ W₂, ∀ B' ∈ W₂, B ≠ B' → Disjoint B B') ∧ 2 * W₂.card ≤ C₂.card ∧
        ∀ x ∈ W₁, 2 * (bipTwinClass W₁ W₂ A x).card ≤ W₁.card
  | none => False

/-- Path count of `cohSoj` is at most `max 1 |C₂|`. -/
theorem count_cohSoj_le (C₁ C₂ : Finset R) (c : R → R → ℕ) :
    (cohSoj C₁ C₂ c).count ≤ max 1 C₂.card := by
  unfold cohSoj
  dsimp only
  split_ifs
  all_goals try exact le_max_left _ _
  · exact (ChoiceTree.count_node_le (B := 1) _ _ fun _ _ => le_rfl).trans
      (by rw [mul_one]; exact (card_filter_le _ _).trans (le_max_right _ _))
  · exact (ChoiceTree.count_node_le (B := 1) _ _ fun _ _ => le_rfl).trans
      (by rw [mul_one]; exact le_max_right _ _)
  · exact (ChoiceTree.count_node_le (B := 1) _ _ fun _ _ => by split_ifs <;> exact le_rfl).trans
      (by rw [mul_one]; exact le_max_right _ _)

/-- Every bipartite leaf of `cohSoj C₁ C₂ c` has left side in `C₁` and right blocks in `C₂`. -/
theorem cohSoj_bip_subset (C₁ C₂ : Finset R) (c : R → R → ℕ) :
    (cohSoj C₁ C₂ c).AllLeaves fun o =>
      ∀ W₁ W₂ A', o = some (.bip W₁ W₂ A') → W₁ ⊆ C₁ ∧ ∀ B ∈ W₂, B ⊆ C₂ := by
  unfold cohSoj
  dsimp only
  split_ifs
  · rintro _ _ _ ⟨⟩
  · rintro _ _ _ _ _ ⟨⟩
    refine ⟨Subset.rfl, fun _ hB => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hB
    exact singleton_subset_iff.mpr (colorComp_subset _ _ _ _ hz)
  · rintro _ _ _ ⟨⟩
    refine ⟨Subset.rfl, fun _ hB => ?_⟩
    obtain ⟨_, _, rfl⟩ := mem_image.mp hB
    exact colorComp_subset _ _ _ _
  · rintro _ _ _ ⟨⟩
  · rintro _ _ _ _ _ ⟨⟩
  · intro y _
    dsimp only
    split_ifs
    · rintro _ _ _ ⟨⟩
      refine ⟨filter_subset _ _, fun _ hB => ?_⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hB
      exact singleton_subset_iff.mpr (filter_subset _ _ hz)
    · rintro _ _ _ ⟨⟩
    · rintro _ _ _ ⟨⟩

/-- In a homogeneous non-clique coherent configuration on `S`, every vertex `y ∈ S` has an
off-diagonal color `b ∈ offCols S c` with `0 < outValency S c y b` and
`2 * outValency S c y b < S.card`. -/
theorem exists_small_offCol {α : Type*} [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (hh : IsHomog S c) (hncl : ¬ IsClique c S) {y : R} (hy : y ∈ S) :
    ∃ b ∈ offCols S c, 0 < outValency S c y b ∧ 2 * outValency S c y b < S.card := by
  have hcl := hncl
  rw [isClique_iff] at hcl
  push Not at hcl
  obtain ⟨u, hu, v, hv, u', hu', v', hv', huv, hu'v', hne⟩ := hcl
  have hpos {p q : R} (hp : p ∈ S) (hq : q ∈ S) : 0 < outValency S c y (c p q) := by
    rw [hc.outValency_eq hy hp (isHomog_iff.mp hh y hy p hp), outValency_eq_card_filter]
    exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  have hsub {p q : R} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
      S.filter (fun z => c y z = c p q) ⊆ S.erase y := fun z hz =>
    mem_erase.mpr ⟨fun e => hpq ((hc.diag_iff hy hy hp hq (e ▸ (mem_filter.mp hz).2)).mp rfl),
      (mem_filter.mp hz).1⟩
  have hcard := card_le_card (union_subset (hsub hu hv huv) (hsub hu' hv' hu'v'))
  rw [card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)),
    card_erase_of_mem hy, ← outValency_eq_card_filter, ← outValency_eq_card_filter] at hcard
  by_cases h₁ : 2 * outValency S c y (c u v) < S.card
  · exact ⟨c u v, mem_offCols.mpr ⟨u, hu, v, hv, huv, rfl⟩, hpos hu hv, h₁⟩
  · exact ⟨c u' v', mem_offCols.mpr ⟨u', hu', v', hv', hu'v', rfl⟩, hpos hu' hv',
      by have := card_pos.mpr ⟨y, hy⟩; omega⟩

private theorem colorComp_ne_of_mem_disconn {S : Finset R} {c : R → R → ℕ} (hc : IsCoh2On S c)
    (hh : IsHomog S c) {r : ℕ} (hr : r ∈ disconn S c) {v : R} (hv : v ∈ S) :
    colorComp S c r v ≠ S := by
  obtain ⟨_, x, hx, hne⟩ := mem_disconn.mp hr
  intro hv'
  exact hne <| eq_of_subset_of_card_le (colorComp_subset S c r x) <| by
    rw [hc.card_colorComp_eq hh r hx hv, hv']

private theorem disjoint_colorComp {α : Type*} [DecidableEq α] {S : Finset R} {c : R → R → α}
    {r : α} {B B' : Finset R} (hB : B ∈ S.image (colorComp S c r))
    (hB' : B' ∈ S.image (colorComp S c r)) (hne : B ≠ B') : Disjoint B B' := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hB
  obtain ⟨y', _, rfl⟩ := mem_image.mp hB'
  exact disjoint_left.mpr fun _ hz hz' =>
    hne ((colorComp_eq_of_mem hz).symm.trans (colorComp_eq_of_mem hz'))

private theorem two_mul_card_colorComps_le {α : Type*} [DecidableEq α] {S : Finset R}
    {c : R → R → α} (hc : IsCoh2On S c) (hh : IsHomog S c) {r : α} (hr : r ∈ offCols S c) :
    2 * (S.image (colorComp S c r)).card ≤ S.card := by
  have hU : (S.image (colorComp S c r)).biUnion id = S := by
    refine Subset.antisymm (fun _ hz => ?_)
      (fun z hz => mem_biUnion.mpr ⟨colorComp S c r z, mem_image_of_mem _ hz,
        self_mem_colorComp hz⟩)
    obtain ⟨_, hB, hzB⟩ := mem_biUnion.mp hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hB
    exact colorComp_subset S c r y hzB
  have hcard := card_biUnion (s := S.image (colorComp S c r)) (t := id)
    fun _ hB _ hB' hne => disjoint_colorComp hB hB' hne
  rw [hU] at hcard
  rw [hcard, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun _ hB => ?_
  obtain ⟨_, hy, rfl⟩ := mem_image.mp hB
  exact hc.two_le_card_colorComp hh hr hy

private theorem bipTwinClass_image_singleton (V B : Finset R) (c : R → R → ℕ) (g : ℕ) (x : R) :
    bipTwinClass V (B.image singleton) (bipEdge c g) x =
      bipTwinClass V B (fun a b => decide (c a b = g)) x := by
  refine Finset.ext fun x' => ?_
  simp only [mem_bipTwinClass, forall_mem_image, bipEdge, mem_singleton, exists_eq_left]

/-- Bundled hypotheses of Coherent Split-or-Johnson (Helfgott-Bajpai-Dona, Proposition 5.8). -/
structure CohHyp (C₁ C₂ : Finset R) (c : R → R → ℕ) : Prop where
  /-- `c` is a classical coherent configuration on `C₁ ∪ C₂`. -/
  coh : IsCoh2On (C₁ ∪ C₂) c
  /-- `C₁` is homogeneous (single diagonal color). -/
  hom₁ : IsHomog C₁ c
  /-- `C₂` is homogeneous (single diagonal color). -/
  hom₂ : IsHomog C₂ c
  /-- `C₁` and `C₂` have distinct diagonal colors. -/
  sep : ∀ x ∈ C₁, ∀ y ∈ C₂, c x x ≠ c y y
  /-- `c` is nonconstant on `C₁ × C₂`. -/
  nonconst : ∃ x ∈ C₁, ∃ y ∈ C₂, ∃ x' ∈ C₁, ∃ y' ∈ C₂, c x y ≠ c x' y'
  /-- `c` is not a clique on `C₂`. -/
  noclique : ¬ IsClique c C₂

namespace CohHyp

variable {C₁ C₂ : Finset R} {c : R → R → ℕ} (H : CohHyp C₁ C₂ c)
include H

private theorem coh₁ : IsCoh2On C₁ c :=
  H.coh.subset subset_union_left fun x hx y hy hxy =>
    (mem_union.mp hy).elim id fun hy₂ => absurd hxy (H.sep x hx y hy₂)

private theorem coh₂ : IsCoh2On C₂ c :=
  H.coh.subset subset_union_right fun x hx y hy hxy =>
    (mem_union.mp hy).elim (fun hy₁ => absurd hxy.symm (H.sep y hy₁ x hx)) id

private theorem two_le_card₂ : 2 ≤ C₂.card := by
  by_contra h
  refine H.noclique (isClique_iff.mpr fun u hu v hv _ _ _ _ huv _ => ?_)
  exact absurd (card_le_one.mp (by omega) u hu v hv) huv

private theorem nonempty₂ : C₂.Nonempty := card_pos.mp (by have := H.two_le_card₂; omega)

private theorem mem_of_color {x y x₀ y₀ : R} (hx : x ∈ C₁ ∪ C₂) (hy : y ∈ C₁ ∪ C₂) (hx₀ : x₀ ∈ C₁)
    (hy₀ : y₀ ∈ C₂) (h : c x y = c x₀ y₀) : x ∈ C₁ ∧ y ∈ C₂ :=
  ⟨(mem_union.mp hx).elim id fun hx₂ =>
      absurd (H.coh.left_diag_eq hx hy (mem_union_left _ hx₀) (mem_union_right _ hy₀) h).symm
        (H.sep x₀ hx₀ x hx₂),
   (mem_union.mp hy).elim (fun hy₁ =>
      absurd (H.coh.right_diag_eq hx hy (mem_union_left _ hx₀) (mem_union_right _ hy₀) h)
        (H.sep y hy₁ y₀ hy₀)) id⟩

private theorem indeg_eq {z w x₀ y₀ : R} (hz : z ∈ C₂) (hw : w ∈ C₂) (hx₀ : x₀ ∈ C₁)
    (hy₀ : y₀ ∈ C₂) :
    (C₁.filter fun x => c x z = c x₀ y₀).card = (C₁.filter fun x => c x w = c x₀ y₀).card := by
  have hfilt (u : R) (hu : u ∈ C₂) :
      (C₁ ∪ C₂).filter (fun x => c x u = c x₀ y₀) = C₁.filter fun x => c x u = c x₀ y₀ :=
    Finset.ext fun x => by
      simp only [mem_filter]
      exact ⟨fun ⟨hx, h⟩ => ⟨(H.mem_of_color hx (mem_union_right _ hu) hx₀ hy₀ h).1, h⟩,
        fun ⟨hx, h⟩ => ⟨mem_union_left _ hx, h⟩⟩
  rw [← hfilt z hz, ← hfilt w hw]
  simpa only [inValency_eq_card_filter] using
    H.coh.inValency_eq (mem_union_right _ hz) (mem_union_right _ hw)
      (isHomog_iff.mp H.hom₂ z hz w hw) (c x₀ y₀)

private theorem outdeg_eq {x x' x₀ y₀ : R} (hx : x ∈ C₁) (hx' : x' ∈ C₁) (hx₀ : x₀ ∈ C₁)
    (hy₀ : y₀ ∈ C₂) :
    (C₂.filter fun z => c x z = c x₀ y₀).card = (C₂.filter fun z => c x' z = c x₀ y₀).card := by
  have hsub (u : R) (hu : u ∈ C₁) :
      C₂.filter (fun z => c u z = c x₀ y₀) = (C₁ ∪ C₂).filter fun z => c u z = c x₀ y₀ :=
    Subset.antisymm (filter_subset_filter _ subset_union_right) fun z hz => by
      obtain ⟨hzU, hcz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(H.mem_of_color (mem_union_left _ hu) hzU hx₀ hy₀ hcz).2, hcz⟩
  rw [hsub x hx, hsub x' hx', ← outValency_eq_card_filter, ← outValency_eq_card_filter]
  exact H.coh.outValency_eq (mem_union_left _ hx) (mem_union_left _ hx')
    (isHomog_iff.mp H.hom₁ x hx x' hx') (c x₀ y₀)

private theorem fiberOn_right {y₀ : R} (hy₀ : y₀ ∈ C₂) :
    fiberOn (C₁ ∪ C₂) c (c y₀ y₀) = C₂ :=
  Finset.ext fun w => by
    simp only [mem_fiberOn, mem_union]
    exact ⟨fun ⟨hw, h⟩ => hw.elim (fun hw₁ => absurd h (H.sep w hw₁ y₀ hy₀)) id,
      fun hw => ⟨Or.inr hw, isHomog_iff.mp H.hom₂ w hw y₀ hy₀⟩⟩

private theorem filter_left_eq {x₀ : R} (hx₀ : x₀ ∈ C₁) (P : R → Prop) [DecidablePred P] :
    (C₁ ∪ C₂).filter (fun x => c x x = c x₀ x₀ ∧ P x) = C₁.filter P :=
  Finset.ext fun x => by
    simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hx, h, hP⟩ => ⟨hx.elim id fun hx₂ => absurd h.symm (H.sep x₀ hx₀ x hx₂), hP⟩,
      fun ⟨hx, hP⟩ => ⟨Or.inl hx, isHomog_iff.mp H.hom₁ x hx x₀ hx₀, hP⟩⟩

omit H in
private theorem singleton_cells_spec {S : Finset R} (hS : S ⊆ C₂) :
    (∀ B ∈ S.image (singleton : R → Finset R), B.Nonempty ∧ B ⊆ C₂) ∧
      ∀ B ∈ S.image (singleton : R → Finset R), ∀ B' ∈ S.image (singleton : R → Finset R),
        B ≠ B' → Disjoint B B' :=
  ⟨fun _ hB => let ⟨z, hz, e⟩ := mem_image.mp hB
      e ▸ ⟨singleton_nonempty z, singleton_subset_iff.mpr (hS hz)⟩,
   fun _ hB _ hB' hne => let ⟨_, _, e⟩ := mem_image.mp hB; let ⟨_, _, e'⟩ := mem_image.mp hB'
      e ▸ e' ▸ disjoint_singleton.mpr fun h => hne (by rw [← e, ← e', h])⟩

private theorem valid_good {r v : ℕ} {y : R} (hy : y ∈ C₂) (hr : r ∈ disconn C₂ c)
    (hgood : ∀ x ∈ C₁,
      2 * (bipTwinClass C₁ (colorComp C₂ c r y) (fun a b => decide (c a b = v)) x).card ≤
        C₁.card) :
    CohValid C₁ C₂ (some (.bip C₁ ((colorComp C₂ c r y).image singleton) (bipEdge c v))) := by
  obtain ⟨hcell, hdisj⟩ := singleton_cells_spec (colorComp_subset C₂ c r y)
  refine ⟨Subset.rfl, by omega, hcell, hdisj, ?_, fun x hx => ?_⟩
  · rw [card_image_of_injective _ singleton_injective]
    exact H.coh₂.two_mul_card_colorComp_le H.hom₂ r
      (colorComp_ne_of_mem_disconn H.coh₂ H.hom₂ hr hy)
  · rw [bipTwinClass_image_singleton]
    exact hgood x hx

private theorem exists_nonedge_contract {r v g : ℕ} {x₁ y₁ y₀ w : R} (hx₁ : x₁ ∈ C₁) (hy₁ : y₁ ∈ C₂)
    (hy₀ : y₀ ∈ C₂) (hw : w ∈ C₂) (hv₁ : c x₁ y₁ = v) (hgv : g ≠ v)
    (hvw : C₁.card < 2 * (C₁.filter fun x => c x w = v).card)
    (hbad : ∃ x ∈ C₁,
      C₁.card < 2 * (bipTwinClass C₁ (colorComp C₂ c r y₀)
        (fun a b => decide (c a b = v)) x).card) :
    ∃ x ∈ C₁, ∃ B ∈ C₂.image (colorComp C₂ c r), bipEdge c g x B = false := by
  obtain ⟨x, hx, hT⟩ := hbad
  refine ⟨x, hx, colorComp C₂ c r y₀, mem_image_of_mem _ hy₀, Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨z, hz, hxz⟩ := (bipEdge_eq_true c g x _).mp h
  have hdisj : Disjoint (bipTwinClass C₁ (colorComp C₂ c r y₀) (fun a b => decide (c a b = v)) x)
      (C₁.filter fun x' => c x' z = v) := disjoint_left.mpr fun x' hx' hxv =>
    hgv (hxz.symm.trans (by simpa [(mem_filter.mp hxv).2] using (mem_bipTwinClass.mp hx').2 z hz))
  have hsub := union_subset (bipTwinClass_subset C₁ (colorComp C₂ c r y₀)
      (fun a b => decide (c a b = v)) x) (filter_subset (fun x' => c x' z = v) C₁)
  have hsum : (bipTwinClass C₁ (colorComp C₂ c r y₀) (fun a b => decide (c a b = v)) x).card +
      (C₁.filter fun x' => c x' z = v).card ≤ C₁.card := by finset_card
  have hin := hv₁ ▸ H.indeg_eq (colorComp_subset C₂ c r y₀ hz) hw hx₁ hy₁
  omega

private theorem valid_contract {r v g : ℕ} (hr : r ∈ disconn C₂ c)
    (hv : v ∈ ((C₁ ×ˢ C₂).image fun p => c p.1 p.2) ∧
      ∃ w ∈ C₂, C₁.card < 2 * (C₁.filter fun x => c x w = v).card)
    (hgood : ∀ y ∈ C₂, ∃ x ∈ C₁,
      C₁.card < 2 * (bipTwinClass C₁ (colorComp C₂ c r y)
        (fun a b => decide (c a b = v)) x).card)
    (hg : g ∈ ((C₁ ×ˢ C₂).image fun p => c p.1 p.2).erase v) :
    CohValid C₁ C₂ (some (.bip C₁ (C₂.image (colorComp C₂ c r)) (bipEdge c g))) := by
  obtain ⟨⟨x₀, y₀⟩, hp₀, hg₀⟩ := mem_image.mp (mem_erase.mp hg).2
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hv.1
  obtain ⟨w, hw, hvw⟩ := hv.2
  obtain ⟨hx₀, hy₀⟩ := mem_product.mp hp₀
  have hS₂ := H.fiberOn_right hy₀
  have hdeg₁ (x : R) (hx : x ∈ C₁) :
      ((C₂.image (colorComp C₂ c r)).filter fun B => bipEdge c g x B).card =
        ((C₂.image (colorComp C₂ c r)).filter fun B => bipEdge c g x₀ B).card := by
    simpa only [hS₂, bipEdge_eq_true] using H.coh.contract_deg_points (c y₀ y₀) r g
      (mem_union_left _ hx) (mem_union_left _ hx₀) (isHomog_iff.mp H.hom₁ x hx x₀ hx₀)
  have hdeg₂ (B : Finset R) (hB : B ∈ C₂.image (colorComp C₂ c r)) :
      (C₁.filter fun x => bipEdge c g x B).card =
        (C₁.filter fun x => bipEdge c g x (colorComp C₂ c r y₀)).card := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hB
    simpa only [hS₂, H.filter_left_eq hx₀, bipEdge_eq_true] using
      H.coh.contract_deg_blocks (c x₀ x₀) (c y₀ y₀) r g (mem_union_right _ hy)
        (mem_union_right _ hy₀) (isHomog_iff.mp H.hom₂ y hy y₀ hy₀) rfl
  exact ⟨Subset.rfl, by omega,
    fun _ hB => let ⟨y, hy, e⟩ := mem_image.mp hB
      e ▸ ⟨⟨y, self_mem_colorComp hy⟩, colorComp_subset _ _ _ _⟩,
    fun _ hB _ hB' hne => disjoint_colorComp hB hB' hne,
    two_mul_card_colorComps_le H.coh₂ H.hom₂ (mem_disconn.mp hr).1,
    fun x _ => two_mul_card_bipTwinClass_le hdeg₁ hdeg₂
      ⟨x₀, hx₀, colorComp C₂ c r y₀, mem_image_of_mem _ hy₀,
        (bipEdge_eq_true c g x₀ _).mpr ⟨y₀, self_mem_colorComp hy₀, hg₀⟩⟩
      (H.exists_nonedge_contract (mem_product.mp hp₁).1 (mem_product.mp hp₁).2 hy₀ hw hv₁
        (mem_erase.mp hg).1 hvw (hgood y₀ hy₀)) x⟩

private theorem rev_iff {x y x₀ y₀ : R} (hx : x ∈ C₁ ∪ C₂) (hy : y ∈ C₁ ∪ C₂) (hx₀ : x₀ ∈ C₁ ∪ C₂)
    (hy₀ : y₀ ∈ C₁ ∪ C₂) : c x y = c x₀ y₀ ↔ c y x = c y₀ x₀ :=
  ⟨fun h => H.coh.transpose_eq hx hy hx₀ hy₀ h, fun h => H.coh.transpose_eq hy hx hy₀ hx₀ h⟩

private theorem semiregular_prim {y x₂ z₂ : R} {v b : ℕ} (hy : y ∈ C₂)
    (hvcols : v ∈ (C₁ ×ˢ C₂).image fun p => c p.1 p.2)
    (hx₂ : x₂ ∈ C₁.filter fun x => c x y = v) (hz₂ : z₂ ∈ C₂.filter fun z => c y z = b) :
    (∀ x ∈ C₁.filter fun x => c x y = v,
      (((C₂.filter fun z => c y z = b).image singleton).filter fun B => bipEdge c v x B).card =
        (((C₂.filter fun z => c y z = b).image singleton).filter
          fun B => bipEdge c v x₂ B).card) ∧
    (∀ B ∈ (C₂.filter fun z => c y z = b).image singleton,
      ((C₁.filter fun x => c x y = v).filter fun x => bipEdge c v x B).card =
        ((C₁.filter fun x => c x y = v).filter fun x => bipEdge c v x {z₂}).card) := by
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hvcols
  obtain ⟨hx₁, hy₁⟩ := mem_product.mp hp₁
  obtain ⟨hz₂C, hz₂b⟩ := mem_filter.mp hz₂
  let m₁ {x} (hx : x ∈ C₁) := mem_union_left C₂ hx
  let m₂ {z} (hz : z ∈ C₂) := mem_union_right C₁ hz
  have hrb {z} (hz : z ∈ C₁ ∪ C₂) := hz₂b ▸ H.rev_iff (m₂ hy) hz (m₂ hy) (m₂ hz₂C)
  have hrv {x w} (hx : x ∈ C₁ ∪ C₂) (hw : w ∈ C₂) := hv₁ ▸ H.rev_iff hx (m₂ hw) (m₁ hx₁) (m₂ hy₁)
  have h₁ (a : R) : (((C₂.filter fun z => c y z = b).image singleton).filter
      fun B => bipEdge c v a B = true).card = interNum (C₁ ∪ C₂) c a y v (c z₂ y) := by
    rw [filter_image, card_image_of_injective _ singleton_injective, interNum_eq_card_filter]
    exact congrArg card (Finset.ext fun z => by
      simp only [mem_filter, bipEdge_eq_true, mem_singleton, exists_eq_left]
      exact ⟨fun ⟨⟨hz, hyz⟩, haz⟩ => ⟨m₂ hz, haz, (hrb (m₂ hz)).mp hyz⟩, fun ⟨hz, haz, hzy⟩ =>
        ⟨⟨(mem_union.mp hz).elim (fun hz₁ => absurd (H.coh.right_diag_eq (m₂ hy) hz (m₂ hy)
          (m₂ hz₂C) (((hrb hz).mpr hzy).trans hz₂b.symm)) (H.sep z hz₁ z₂ hz₂C)) id,
          (hrb hz).mpr hzy⟩, haz⟩⟩)
  have h₂ (w : R) (hw : w ∈ C₂) : ((C₁.filter fun x => c x y = v).filter
      fun x => bipEdge c v x {w} = true).card = interNum (C₁ ∪ C₂) c w y (c y₁ x₁) v := by
    rw [interNum_eq_card_filter]
    exact congrArg card (Finset.ext fun x => by
      simp only [mem_filter, bipEdge_eq_true, mem_singleton, exists_eq_left]
      exact ⟨fun ⟨⟨hx, h1⟩, h2⟩ => ⟨m₁ hx, (hrv (m₁ hx) hw).mp h2, h1⟩,
        fun ⟨hx, hwx, h1⟩ => ⟨⟨(H.mem_of_color hx (m₂ hy) hx₁ hy₁ (h1.trans hv₁.symm)).1, h1⟩,
          (hrv hx hw).mpr hwx⟩⟩)
  exact ⟨fun x hx => by
      rw [h₁ x, h₁ x₂]
      exact H.coh.interNum_eq (m₁ (mem_filter.mp hx).1) (m₂ hy) (m₁ (mem_filter.mp hx₂).1) (m₂ hy)
        ((mem_filter.mp hx).2.trans (mem_filter.mp hx₂).2.symm) _ _,
    fun _ hB => by
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hB
      rw [h₂ z (mem_filter.mp hz).1, h₂ z₂ hz₂C]
      exact H.coh.interNum_eq (m₂ (mem_filter.mp hz).1) (m₂ hy) (m₂ hz₂C) (m₂ hy)
        ((hrb (m₂ (mem_filter.mp hz).1)).mp (mem_filter.mp hz).2) _ _⟩

private theorem exists_nonedge_prim {y x₂ z₂ : R} {v b : ℕ} (hy : y ∈ C₂) (hprim : disconn C₂ c = ∅)
    (hvcols : v ∈ (C₁ ×ˢ C₂).image fun p => c p.1 p.2) (hboff : b ∈ offCols C₂ c)
    (hx₂ : x₂ ∈ C₁.filter fun x => c x y = v) (hz₂ : z₂ ∈ C₂.filter fun z => c y z = b) :
    ∃ x ∈ C₁.filter fun x => c x y = v,
      ∃ B ∈ (C₂.filter fun z => c y z = b).image singleton, bipEdge c v x B = false := by
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hvcols
  obtain ⟨hx₁, hy₁⟩ := mem_product.mp hp₁
  let m₁ {x} (hx : x ∈ C₁) := mem_union_left C₂ hx
  let m₂ {z} (hz : z ∈ C₂) := mem_union_right C₁ hz
  have hz₂C : z₂ ∈ C₂ := (mem_filter.mp hz₂).1
  by_contra hall
  push Not at hall
  have hTyz (x : R) (hx : x ∈ C₁) : c x y = v ↔ c x z₂ = v := by
    have heq := eq_of_subset_of_card_le (fun x' hx' => mem_filter.mpr ⟨(mem_filter.mp hx').1, by
        simpa [bipEdge_eq_true] using hall x' hx' {z₂} (mem_image_of_mem _ hz₂)⟩)
      (hv₁ ▸ H.indeg_eq hz₂C hy hx₁ hy₁).le
    simpa only [mem_filter, hx, true_and, eq_iff_iff] using congrArg (x ∈ ·) heq
  have hrv {x a} (hx : x ∈ C₁ ∪ C₂) (ha : a ∈ C₂) := hv₁ ▸ H.rev_iff hx (m₂ ha) (m₁ hx₁) (m₂ hy₁)
  have hTw {a w : R} (ha : a ∈ C₂) (hw : w ∈ C₂) : (∀ x ∈ C₁, c x a = v ↔ c x w = v) ↔
      ∀ x ∈ C₁ ∪ C₂, c x x = c x₁ x₁ → (c a x = c y₁ x₁ ↔ c w x = c y₁ x₁) :=
    ⟨fun h x hx hxx => (hrv hx ha).symm.trans <| (h x <| (mem_union.mp hx).elim id fun h₂ =>
        absurd hxx.symm (H.sep x₁ hx₁ x h₂)).trans (hrv hx hw),
     fun h x hx => (hrv (m₁ hx) ha).trans <|
        (h x (m₁ hx) (isHomog_iff.mp H.hom₁ x hx x₁ hx₁)).trans (hrv (m₁ hx) hw).symm⟩
  have htrans {a w : R} (ha : a ∈ C₂) (hw : w ∈ C₂) (h : c y z₂ = c a w) :=
    (hTw ha hw).mpr ((H.coh.twin_iff (c x₁ x₁) (c y₁ x₁) (m₂ hy) (m₂ hz₂C)
      (m₂ ha) (m₂ hw) h).mp ((hTw hy hz₂C).mp hTyz))
  have hcomp : colorComp C₂ c b y = C₂ :=
    by_contra fun hne => notMem_empty b (hprim ▸ mem_disconn.mpr ⟨hboff, y, hy, hne⟩)
  have hall' (w : R) (hw : w ∈ C₂) : ∀ x ∈ C₁, c x y = v ↔ c x w = v := by
    induction (mem_colorComp.mp (hcomp.symm ▸ hw : w ∈ colorComp C₂ c b y)).2 with
    | refl => exact fun _ _ => Iff.rfl
    | @tail a a' _ hab ih =>
      obtain ⟨haC, ha'C, hab'⟩ := colorAdj_iff.mp hab
      exact fun x hx => (ih haC x hx).trans (hab'.elim
        (fun h => htrans haC ha'C ((mem_filter.mp hz₂).2.trans h.symm) x hx)
        (fun h => (htrans ha'C haC ((mem_filter.mp hz₂).2.trans h.symm) x hx).symm))
  have hconst (x : R) (hx : x ∈ C₁) (w : R) (hw : w ∈ C₂) : c x w = v := by
    have hdeg := hv₁ ▸ H.outdeg_eq hx (mem_filter.mp hx₂).1 hx₁ hy₁
    rw [filter_true_of_mem fun z hz => (hall' z hz x₂ (mem_filter.mp hx₂).1).mp
      (mem_filter.mp hx₂).2] at hdeg
    exact ((mem_filter (p := fun z => c x z = v)).mp
      ((eq_of_subset_of_card_le (filter_subset _ _) hdeg.ge).symm ▸ hw)).2
  obtain ⟨x, hx, w, hw, x', hx', w', hw', hne⟩ := H.nonconst
  exact hne ((hconst x hx w hw).trans (hconst x' hx' w' hw').symm)

private theorem valid_prim {y : R} {v b : ℕ} (hy : y ∈ C₂) (hprim : disconn C₂ c = ∅)
    (hv : v ∈ ((C₁ ×ˢ C₂).image fun p => c p.1 p.2) ∧
      C₁.card < 2 * (C₁.filter fun x => c x y = v).card)
    (hb : b ∈ offCols C₂ c ∧ 0 < (C₂.filter fun z => c y z = b).card ∧
      2 * (C₂.filter fun z => c y z = b).card < C₂.card) :
    CohValid C₁ C₂ (some (.bip (C₁.filter fun x => c x y = v)
      ((C₂.filter fun z => c y z = b).image singleton) (bipEdge c v))) := by
  obtain ⟨⟨x₁, y₁⟩, hp₁, hv₁⟩ := mem_image.mp hv.1
  obtain ⟨x₂, hx₂⟩ := card_pos.mp (show 0 < (C₁.filter fun x => c x y = v).card by omega)
  obtain ⟨z₂, hz₂⟩ := card_pos.mp hb.2.1
  obtain ⟨hdeg₁, hdeg₂⟩ := H.semiregular_prim hy hv.1 hx₂ hz₂
  obtain ⟨hcell, hdisj⟩ := singleton_cells_spec (filter_subset (fun z => c y z = b) C₂)
  have hin := hv₁ ▸ H.indeg_eq (mem_filter.mp hz₂).1 hy
    (mem_product.mp hp₁).1 (mem_product.mp hp₁).2
  obtain ⟨x, hx⟩ := inter_nonempty_of_card_lt_card_add_card
    (filter_subset (fun x => c x y = v) C₁) (filter_subset (fun x => c x z₂ = v) C₁) (by omega)
  exact ⟨filter_subset _ _, by omega, hcell, hdisj,
    by rw [card_image_of_injective _ singleton_injective]; omega,
    fun x' _ => two_mul_card_bipTwinClass_le hdeg₁ hdeg₂
      ⟨x, (mem_inter.mp hx).1, {z₂}, mem_image_of_mem _ hz₂,
        by simp [(mem_filter.mp (mem_inter.mp hx).2).2]⟩
      (H.exists_nonedge_prim hy hprim hv.1 hb.1 hx₂ hz₂) x'⟩

end CohHyp

omit [DecidableEq R] in
private theorem ofColoring_valid_of_no_majority {C₁ C₂ : Finset R} {c : R → R → ℕ} {w : R}
    (hw : w ∈ C₂) (h : ¬ (((C₁ ×ˢ C₂).image fun p => c p.1 p.2).filter fun k =>
      C₁.card < 2 * (C₁.filter fun x => c x w = k).card).Nonempty) :
    IsColoredPartition C₁ (C₁.card / 2) (ColoredPartition.ofColoring C₁ fun x => c x w) :=
  isColoredPartition_ofColoring fun x hx => (Nat.le_div_iff_mul_le (by omega)).mpr <|
    not_lt.mp fun hlt => h ⟨c x w, mem_filter.mpr
      ⟨mem_image.mpr ⟨(x, w), mem_product.mpr ⟨hx, hw⟩, rfl⟩, by omega⟩⟩

private theorem cohSoj_imprim2 {C₁ C₂ : Finset R} {c : R → R → ℕ} (H : CohHyp C₁ C₂ c)
    (hd₁ : ¬ (disconn C₁ c).Nonempty) (hd₂ : (disconn C₂ c).Nonempty) :
    (cohSoj C₁ C₂ c).Live ∧ (cohSoj C₁ C₂ c).AllLeaves (CohValid C₁ C₂) := by
  unfold cohSoj
  rw [dite_eq_right hd₁, dite_eq_left hd₂]
  dsimp only
  have hred := min'_mem _ hd₂
  generalize (disconn C₂ c).min' hd₂ = r at hred ⊢
  split_ifs with hv hG hg
  · obtain ⟨_, hB⟩ := hG
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    exact ⟨⟨⟨y₀, mem_filter.mpr ⟨hy₀, hB⟩⟩, fun _ _ => trivial⟩, fun _ hy =>
      H.valid_good (mem_filter.mp hy).1 hred (mem_filter.mp (mem_filter.mp hy).2).2⟩
  · exact ⟨trivial, H.valid_contract hred (mem_filter.mp (min'_mem _ hv))
      (fun y hy => by_contra fun hnot =>
        hG ⟨colorComp C₂ c r y, mem_filter.mpr ⟨mem_image_of_mem _ hy, by simpa using hnot⟩⟩)
      (min'_mem _ hg)⟩
  · obtain ⟨x, hx, w, hw, x', hx', w', hw', hne⟩ := H.nonconst
    exact absurd (if hxw : c x w = _ then
        ⟨c x' w', mem_erase.mpr ⟨fun h => hne (hxw.trans h.symm),
          mem_image.mpr ⟨(x', w'), mem_product.mpr ⟨hx', hw'⟩, rfl⟩⟩⟩
      else ⟨c x w, mem_erase.mpr ⟨hxw, mem_image.mpr ⟨(x, w), mem_product.mpr ⟨hx, hw⟩, rfl⟩⟩⟩) hg
  · exact ⟨⟨H.nonempty₂, fun _ _ => trivial⟩, fun w hw => ofColoring_valid_of_no_majority hw
      fun ⟨k, hk⟩ => hv ⟨k, mem_filter.mpr ⟨(mem_filter.mp hk).1, w, hw, (mem_filter.mp hk).2⟩⟩⟩

/-- **Coherent Split-or-Johnson (combinatorial core)** (Helfgott-Bajpai-Dona, Proposition 5.8,
incorporating Babai's January 2017 UPCC fix; the `|C₁|^{O(1)}` polynomial-time algorithm and
certification are not part of this module and are deferred to the downstream Babai algorithmic
track): under `CohHyp C₁ C₂ c`, the canonical choice tree `cohSoj C₁ C₂ c` is live, has at most
`|C₂|` paths, and every reachable leaf satisfies `CohValid C₁ C₂`. -/
theorem coherent_split_or_johnson {C₁ C₂ : Finset R} {c : R → R → ℕ} (H : CohHyp C₁ C₂ c) :
    (cohSoj C₁ C₂ c).Live ∧ (cohSoj C₁ C₂ c).count ≤ C₂.card ∧
      (cohSoj C₁ C₂ c).AllLeaves (CohValid C₁ C₂) := by
  have hcnt : (cohSoj C₁ C₂ c).count ≤ C₂.card :=
    (count_cohSoj_le C₁ C₂ c).trans (max_le (by have := H.two_le_card₂; omega) le_rfl)
  by_cases hd₁ : (disconn C₁ c).Nonempty
  · have hmem := mem_disconn.mp (min'_mem _ hd₁)
    obtain ⟨w, hw, _⟩ := hmem.2
    have := card_pos.mpr ⟨w, hw⟩
    refine ⟨?_, hcnt, ?_⟩ <;> (unfold cohSoj; rw [dite_eq_left hd₁])
    · trivial
    · exact isColoredPartition_ofColorComp Subset.rfl (by omega) (by omega)
        ⟨0, fun _ h => iff_of_true h rfl⟩ H.coh₁ H.hom₁ hmem.1 hmem.2
  · by_cases hd₂ : (disconn C₂ c).Nonempty
    · exact let ⟨hl, ha⟩ := cohSoj_imprim2 H hd₁ hd₂; ⟨hl, hcnt, ha⟩
    · refine ⟨?_, hcnt, ?_⟩ <;> (unfold cohSoj; rw [dite_eq_right hd₁, dite_eq_right hd₂])
      · exact ⟨H.nonempty₂, fun _ _ => by dsimp only; split_ifs <;> trivial⟩
      · intro y hy
        dsimp only
        split_ifs with hvy hb
        · exact H.valid_prim hy (not_nonempty_iff_eq_empty.mp hd₂)
            (mem_filter.mp (min'_mem _ hvy)) (mem_filter.mp (min'_mem _ hb))
        · obtain ⟨b, hbo, h1, h2⟩ := exists_small_offCol H.coh₂ H.hom₂ H.noclique hy
          rw [outValency_eq_card_filter] at h1 h2
          exact absurd ⟨b, mem_filter.mpr ⟨hbo, h1, h2⟩⟩ hb
        · exact ofColoring_valid_of_no_majority hy hvy

end CoherentSoJ

/-! ### Permutation equivariance of `cohSoj` -/

section Relabel

section GenericRelabel

variable {G X β : Type*} [Group G] [MulAction G X] [DecidableEq X]

private theorem filter_smul_eq (g : G) (S : Finset X) {p q : X → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x, p (g • x) ↔ q x) : (g • S).filter p = g • S.filter q := by
  ext x
  rw [mem_filter, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_filter, ← h, smul_inv_smul]

@[local simp] private theorem image_smul_finset [DecidableEq β] (g : G) (S : Finset X)
    (f : X → β) : (g • S).image f = S.image fun x => f (g • x) := by
  rw [smul_finset_def, image_image]
  rfl

@[local simp] private theorem card_filter_smul_finset (g : G) (S : Finset X) (p : X → Prop)
    [DecidablePred p] : ((g • S).filter p).card = (S.filter fun x => p (g • x)).card := by
  rw [filter_smul_eq g S (fun _ => Iff.rfl), card_smul_finset]

@[local simp] private theorem exists_mem_smul_finset {g : G} {S : Finset X} {p : X → Prop} :
    (∃ x ∈ g • S, p x) ↔ ∃ x ∈ S, p (g • x) :=
  ⟨fun ⟨x, hx, h⟩ => ⟨g⁻¹ • x, inv_smul_mem_iff.mpr hx, by rwa [smul_inv_smul]⟩,
    fun ⟨x, hx, h⟩ => ⟨g • x, smul_mem_smul_finset hx, h⟩⟩

@[local simp] private theorem forall_mem_smul_finset {g : G} {S : Finset X} {p : X → Prop} :
    (∀ x ∈ g • S, p x) ↔ ∀ x ∈ S, p (g • x) :=
  ⟨fun h x hx => h _ (smul_mem_smul_finset hx), fun h x hx => by
    have := h _ (inv_smul_mem_iff.mpr hx)
    rwa [smul_inv_smul] at this⟩

@[local simp] private theorem image_singleton_smul_finset (g : G) (S : Finset X) :
    (g • S).image (singleton : X → Finset X) = g • S.image singleton := by
  rw [image_smul_finset, smul_finset_def, image_image]
  exact image_congr fun x _ => (smul_finset_singleton (a := g) x).symm

omit [MulAction G X] [DecidableEq X] in
private theorem image_smul_comp [DecidableEq β] [MulAction G β] (g : G) (S : Finset X)
    (f : X → β) : S.image (fun x => g • f x) = g • S.image f := by
  rw [smul_finset_def, image_image]
  rfl

private theorem smul_finset_eq_map_toPerm (g : G) (S : Finset X) :
    g • S = S.map (MulAction.toPerm g).toEmbedding := by
  rw [map_eq_image, smul_finset_def]
  rfl

end GenericRelabel

section CohSojRelabel

variable {R : Type*} [DecidableEq R]

@[local simp] private theorem offCols_smul (σ : Equiv.Perm R) (S : Finset R) (c : R → R → ℕ) :
    offCols (σ • S) (relab2 σ c) = offCols S c := by
  ext k
  simp only [mem_offCols, exists_mem_smul_finset, relab2_smul, ne_eq, smul_left_cancel_iff]

omit [DecidableEq R] in
private theorem relab2_perm_eq (σ : Equiv.Perm R) (c : R → R → ℕ) :
    relab2 σ c = fun a b => c (σ.symm a) (σ.symm b) :=
  funext fun a => funext fun b => relab2_apply σ c a b

@[local simp] private theorem colorComp_smul (σ : Equiv.Perm R) (S : Finset R) (c : R → R → ℕ)
    (r : ℕ) (x : R) : colorComp (σ • S) (relab2 σ c) r (σ • x) = σ • colorComp S c r x := by
  rw [smul_finset_eq_map_toPerm, smul_finset_eq_map_toPerm, relab2_perm_eq]
  exact colorComp_relabel S c r σ x

private theorem colorComp_smul' (σ : Equiv.Perm R) (S : Finset R) (c : R → R → ℕ) (r : ℕ)
    (x : R) : colorComp (σ • S) (relab2 σ c) r x = σ • colorComp S c r (σ⁻¹ • x) := by
  rw [← colorComp_smul, smul_inv_smul]

@[local simp] private theorem disconn_smul (σ : Equiv.Perm R) (S : Finset R) (c : R → R → ℕ) :
    disconn (σ • S) (relab2 σ c) = disconn S c := by
  ext r
  simp only [mem_disconn, offCols_smul, exists_mem_smul_finset, colorComp_smul, ne_eq,
    smul_left_cancel_iff]

@[local simp] private theorem bipEdge_relab (σ : Equiv.Perm R) (c : R → R → ℕ) (k : ℕ) :
    bipEdge (relab2 σ c) k = relab2 σ (bipEdge c k) :=
  funext fun x => funext fun B => Bool.eq_iff_iff.mpr (by
    simp only [relab2_apply, bipEdge_eq_true]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨σ⁻¹ • y, smul_mem_smul_finset hy, h⟩,
      fun ⟨_, hy, h⟩ => let ⟨y₀, hy₀, he⟩ := mem_smul_finset.mp hy
        ⟨y₀, hy₀, by rwa [he]⟩⟩)

private theorem ofColoring_smul (σ : Equiv.Perm R) (S : Finset R) {f f' : R → ℕ}
    (hf : ∀ y, f' (σ • y) = f y) :
    ColoredPartition.ofColoring (σ • S) f' = σ • ColoredPartition.ofColoring S f := by
  have hfe : f' = fun v => f (σ.symm v) := funext fun v => by
    have := hf (σ⁻¹ • v); rwa [smul_inv_smul] at this
  rw [hfe, smul_finset_eq_map_toPerm]
  exact (ColoredPartition.ofColoring_relabel S f σ).symm

private theorem bipTwinClass_smul {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {G : Type*} [Group G] [MulAction G X] [MulAction G Y] (g : G) (V₁ : Finset X) (V₂ : Finset Y)
    {A A' : X → Y → Bool} (hA : ∀ a b, A' (g • a) (g • b) = A a b) (x : X) :
    bipTwinClass (g • V₁) (g • V₂) A' (g • x) = g • bipTwinClass V₁ V₂ A x := by
  ext y
  rw [mem_bipTwinClass, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_bipTwinClass]
  refine and_congr_right fun _ => ?_
  rw [forall_mem_smul_finset]
  exact forall₂_congr fun s _ => by rw [hA, ← hA (g⁻¹ • y) s, smul_inv_smul]

@[local simp] private theorem crossCols_smul (σ : Equiv.Perm R) (C₁ C₂ : Finset R)
    (c : R → R → ℕ) : ((σ • C₁) ×ˢ (σ • C₂)).image (fun p => relab2 σ c p.1 p.2) =
      (C₁ ×ˢ C₂).image fun p => c p.1 p.2 := by
  ext k
  simp only [mem_image, mem_product, Prod.exists, relab2_apply]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨σ⁻¹ • a, σ⁻¹ • b,
      ⟨inv_smul_mem_iff.mpr ha, inv_smul_mem_iff.mpr hb⟩, h⟩,
    fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨σ • a, σ • b,
      ⟨smul_mem_smul_finset ha, smul_mem_smul_finset hb⟩, by rwa [inv_smul_smul, inv_smul_smul]⟩⟩

private theorem cohSoj_relabel_imprim2 (σ : Equiv.Perm R) (C₁ C₂ : Finset R) (c : R → R → ℕ)
    (h₁ : ¬ (disconn C₁ c).Nonempty) (h₂ : (disconn C₂ c).Nonempty) :
    cohSoj (σ • C₁) (σ • C₂) (relab2 σ c) = (cohSoj C₁ C₂ c).act σ := by
  unfold cohSoj
  simp only [disconn_smul, crossCols_smul, dite_eq_right h₁, dite_eq_left h₂,
    exists_mem_smul_finset, card_smul_finset, card_filter_smul_finset, relab2_smul]
  set cols := (C₁ ×ˢ C₂).image fun p => c p.1 p.2
  set r := (disconn C₂ c).min' h₂
  by_cases hv : (cols.filter fun k =>
      ∃ w ∈ C₂, C₁.card < 2 * (C₁.filter fun x => c x w = k).card).Nonempty
  · rw [dite_eq_left hv, dite_eq_left hv]
    set v := (cols.filter fun k =>
      ∃ w ∈ C₂, C₁.card < 2 * (C₁.filter fun x => c x w = k).card).min' hv
    have Egood : ((σ • C₂).image (colorComp (σ • C₂) (relab2 σ c) r)).filter (fun B =>
        ∀ x ∈ σ • C₁, 2 * (bipTwinClass (σ • C₁) B (fun x y => decide (relab2 σ c x y = v)) x).card
          ≤ C₁.card) =
        σ • (C₂.image (colorComp C₂ c r)).filter (fun B =>
          ∀ x ∈ C₁, 2 * (bipTwinClass C₁ B (fun x y => decide (c x y = v)) x).card ≤ C₁.card) := by
      simp only [image_smul_finset, colorComp_smul]
      rw [image_smul_comp, filter_smul_eq σ _ (fun B => by
        simp only [forall_mem_smul_finset]
        exact forall₂_congr fun x _ => by
          rw [bipTwinClass_smul σ C₁ B (A := fun a b => decide (c a b = v))
            (fun a b => by simp only [relab2_smul]) x, card_smul_finset])]
    rw [Egood]
    simp only [smul_finset_nonempty]
    split_ifs with hG hg
    · rw [ChoiceTree.act_node]
      exact congrArg₂ ChoiceTree.node
        (filter_smul_eq σ C₂ fun y => by rw [colorComp_smul, smul_mem_smul_finset_iff])
        (funext fun y => by
          simp only [ChoiceTree.act_leaf, Option.smul_some, CohOut.smul_bip, colorComp_smul',
            image_singleton_smul_finset, bipEdge_relab])
    · simp only [ChoiceTree.act_leaf, Option.smul_some, CohOut.smul_bip, bipEdge_relab,
        image_smul_finset, colorComp_smul, image_smul_comp]
    · rfl
  · rw [dite_eq_right hv, dite_eq_right hv, ChoiceTree.act_node]
    exact congrArg (ChoiceTree.node _) (funext fun w => by
      simp only [ChoiceTree.act_leaf, Option.smul_some, CohOut.smul_part]
      congr 3
      exact ofColoring_smul σ C₁ fun x => by rw [relab2_apply, inv_smul_smul])

private theorem cohSoj_relabel_prim2 (σ : Equiv.Perm R) (C₁ C₂ : Finset R) (c : R → R → ℕ)
    (h₁ : ¬ (disconn C₁ c).Nonempty) (h₂ : ¬ (disconn C₂ c).Nonempty) :
    cohSoj (σ • C₁) (σ • C₂) (relab2 σ c) = (cohSoj C₁ C₂ c).act σ := by
  unfold cohSoj
  simp only [disconn_smul, crossCols_smul, dite_eq_right h₁, dite_eq_right h₂, ChoiceTree.act_node]
  refine congrArg (ChoiceTree.node _) (funext fun y => ?_)
  obtain ⟨y, rfl⟩ : ∃ y₀, y = σ • y₀ := ⟨σ⁻¹ • y, (smul_inv_smul σ y).symm⟩
  simp only [inv_smul_smul, card_smul_finset, card_filter_smul_finset, relab2_smul, offCols_smul]
  split_ifs with hv hb
  · set v := (((C₁ ×ˢ C₂).image fun p => c p.1 p.2).filter fun k =>
      C₁.card < 2 * (C₁.filter fun x => c x y = k).card).min' hv
    set b := ((offCols C₂ c).filter fun b =>
      0 < (C₂.filter fun z => c y z = b).card ∧ 2 * (C₂.filter fun z => c y z = b).card < C₂.card
      ).min' hb
    simp only [ChoiceTree.act_leaf, Option.smul_some, CohOut.smul_bip, bipEdge_relab]
    rw [filter_smul_eq σ C₁ (q := fun x => c x y = v) (fun _ => by simp only [relab2_smul]),
      filter_smul_eq σ C₂ (q := fun z => c y z = b) (fun _ => by simp only [relab2_smul]),
      image_singleton_smul_finset]
  · rfl
  · simp only [ChoiceTree.act_leaf, Option.smul_some, CohOut.smul_part]
    exact congrArg (ChoiceTree.leaf ∘ some ∘ CohOut.part)
      (ofColoring_smul σ C₁ fun x => relab2_smul σ c x y)

/-- **Coherent Split-or-Johnson is canonical**: relabeling by `σ : Equiv.Perm R` commutes with
`cohSoj` as a literal equality of choice trees. -/
theorem cohSoj_relabel (σ : Equiv.Perm R) (C₁ C₂ : Finset R) (c : R → R → ℕ) :
    cohSoj (σ • C₁) (σ • C₂) (relab2 σ c) = (cohSoj C₁ C₂ c).act σ := by
  by_cases h₁ : (disconn C₁ c).Nonempty
  · unfold cohSoj
    simp only [disconn_smul, dite_eq_left h₁, ChoiceTree.act_leaf, Option.smul_some,
      CohOut.smul_part]
    have hcc := (ColoredPartition.ofColorComp_relabel C₁ C₁ c
      ((disconn C₁ c).min' h₁) (fun _ => 0) σ).symm
    have hmap : C₁.map σ.toEmbedding = σ • C₁ := by rw [map_eq_image, smul_finset_def]; rfl
    rw [hmap, ← relab2_perm_eq] at hcc
    exact congrArg (ChoiceTree.leaf ∘ some ∘ CohOut.part) hcc
  · by_cases h₂ : (disconn C₂ c).Nonempty
    · exact cohSoj_relabel_imprim2 σ C₁ C₂ c h₁ h₂
    · exact cohSoj_relabel_prim2 σ C₁ C₂ c h₁ h₂

end CohSojRelabel

end Relabel

/-! ### Non-vacuity and equivariance witness -/

section Witnesses

private example :
    let R := Fin 6 ⊕ Fin 3
    let p : Fin 6 → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
    let C₁ : Finset R := univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let C₂ : Finset R := univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let c : R → R → ℕ := fun a b => match a, b with
      | .inl i, .inl j => (j - i).val
      | .inr i, .inr j => 10 + (j - i).val
      | .inl i, .inr j => 20 + (j - p i).val
      | .inr i, .inl j => 30 + (p j - i).val
    let σ : Equiv.Perm R := Equiv.swap (.inl 0) (.inl 3)
    CohHyp C₁ C₂ c ∧ (cohSoj C₁ C₂ c).Live ∧ (cohSoj C₁ C₂ c).count ≤ C₂.card ∧
      (cohSoj C₁ C₂ c).AllLeaves (CohValid C₁ C₂) ∧
      cohSoj (σ • C₁) (σ • C₂) (relab2 σ c) = (cohSoj C₁ C₂ c).act σ := by
  intro R p C₁ C₂ c σ
  have hp : ∀ i j : Fin 6, p (i + j) = p i + p j := by decide
  have hps : ∀ i j : Fin 6, p (i - j) = p i - p j := by decide
  have hf6 : ∀ {i j i' j' : Fin 6}, j - i = j' - i' → j + (i' - i) = j' := by decide
  have hf3 : ∀ {i j i' j' : Fin 3}, j - i = j' - i' →
      j + (i' - i) = j' ∧ i + (j' - j) = i' := by decide
  let act (a : Fin 6) : Equiv.Perm R :=
    ⟨fun r => match r with | .inl i => .inl (i + a) | .inr j => .inr (j + p a),
     fun r => match r with | .inl i => .inl (i - a) | .inr j => .inr (j - p a),
     fun r => by rcases r with _ | _ <;> simp, fun r => by rcases r with _ | _ <;> simp⟩
  have hpres (a : Fin 6) (u v : R) : c (act a u) (act a v) = c u v := by
    rcases u with i | i <;> rcases v with j | j <;>
      simp only [c, act, Equiv.coe_fn_mk, hp, add_sub_add_right_eq_sub]
  have htrans (u v u' v' : R) (h : c u v = c u' v') :
      ∃ a : Fin 6, act a u = u' ∧ act a v = v' := by
    rcases u with i | i <;> rcases v with j | j <;>
      rcases u' with i' | i' <;> rcases v' with j' | j'
    all_goals simp only [c] at h
    · exact ⟨i' - i, by simp [act], congrArg Sum.inl (hf6 (Fin.ext h))⟩
    all_goals try exact absurd h (by omega)
    · refine ⟨i' - i, by simp [act], ?_⟩
      rw [show act (i' - i) (.inr j) = .inr (j + (p i' - p i)) by simp [act, hps]]
      exact congrArg Sum.inr (hf3 (Fin.ext (by omega))).1
    · refine ⟨j' - j, ?_, by simp [act]⟩
      rw [show act (j' - j) (.inr i) = .inr (i + (p j' - p j)) by simp [act, hps]]
      exact congrArg Sum.inr (hf3 (Fin.ext (by omega))).2
    · let a : Fin 6 := ⟨(i' - i).val, by omega⟩
      have hpa : p a = i' - i := Fin.ext (Nat.mod_eq_of_lt (i' - i).isLt)
      refine ⟨a, by simp [act, hpa], ?_⟩
      rw [show act a (.inr j) = .inr (j + (i' - i)) by simp [act, hpa]]
      exact congrArg Sum.inr (hf3 (Fin.ext (by omega))).1
  have hcoh : IsCoherent2 c := IsCoherent2.of_card_filter
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨hu, hv⟩ =>
      hu ▸ hv ▸ (act a).injective.eq_iff.symm)
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨hu, hv⟩ => hu ▸ hv ▸ (hpres a _ _).symm)
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨hu, _⟩ => hu ▸ (hpres a _ _).symm)
    (fun h => (htrans _ _ _ _ h).elim fun a ⟨_, hv⟩ => hv ▸ (hpres a _ _).symm)
    (fun h _ _ => (htrans _ _ _ _ h).elim fun a ⟨hu, hv⟩ =>
      card_equiv (act a) fun _ => by simp only [mem_filter, mem_univ, true_and, ← hu, ← hv, hpres])
  have hHyp : CohHyp C₁ C₂ c :=
    ⟨(show C₁ ∪ C₂ = univ from Finset.ext fun r => by rcases r with _ | _ <;> simp [C₁, C₂]) ▸
        hcoh.isCoh2On_univ,
     isHomog_iff.mpr fun r hx r' hy => by
       rcases r with _ | _ <;> rcases r' with _ | _ <;> simp [C₁, c] at hx hy ⊢,
     isHomog_iff.mpr fun r hx r' hy => by
       rcases r with _ | _ <;> rcases r' with _ | _ <;> simp [C₂, c] at hx hy ⊢,
     fun r hx r' hy => by
       rcases r with _ | _ <;> rcases r' with _ | _ <;> simp [C₁, C₂, c] at hx hy ⊢,
     ⟨.inl 0, mem_map_of_mem _ (mem_univ _), .inr 0, mem_map_of_mem _ (mem_univ _),
      .inl 0, mem_map_of_mem _ (mem_univ _), .inr 1, mem_map_of_mem _ (mem_univ _), by decide⟩,
     fun hcl => by
       have := isClique_iff.mp hcl (.inr 0) (mem_map_of_mem _ (mem_univ _)) (.inr 1)
         (mem_map_of_mem _ (mem_univ _)) (.inr 0) (mem_map_of_mem _ (mem_univ _)) (.inr 2)
         (mem_map_of_mem _ (mem_univ _)) (by decide) (by decide)
       simp [c] at this⟩
  have hmain := coherent_split_or_johnson hHyp
  exact ⟨hHyp, hmain.1, hmain.2.1, hmain.2.2, cohSoj_relabel σ C₁ C₂ c⟩

end Witnesses

end Cslib.Combinatorics.SplitOrJohnson
