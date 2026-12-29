/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JohnsonScheme
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion
import CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.FinsetCard

/-!
# Classical Coherent Configurations, Ray-Chaudhuri–Wilson, Large Cliques, and Johnson Bridge

Structural theorems for classical coherent configurations needed by Babai's Design Lemma and
Split-or-Johnson: intersection numbers and valency regularity identities, symmetry of majority
colors, absence of large cliques in non-clique homogeneous configurations, walk-count and
component-size invariance, twin determination, contraction semiregularity, uniprimitive common
neighbors, the Ray-Chaudhuri–Wilson inequality for `t`-designs, the large-clique twin lemma,
and the Johnson-scheme recognition bridge into `Cslib.ForMathlib.SimpleGraph.JohnsonScheme`.

## Main definitions

* `Cslib.Combinatorics.CoherentConfig.outValency`,
  `Cslib.Combinatorics.CoherentConfig.inValency`,
  `Cslib.Combinatorics.CoherentConfig.interNum`: out-valency, in-valency, and intersection
  numbers in a binary coloring on a finite set `S`.
* `Cslib.Combinatorics.CoherentConfig.walkCount`: count of walks following a prescribed color
  sequence.
* `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding`: embedding of a binary coloring on `S`
  as the Johnson association scheme `J(m, t)`.

## Main results

* `Cslib.Combinatorics.CoherentConfig.IsCoh2On.interNum_eq`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.card_colorClass_out_eq`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.card_colorClass_in_eq`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.outValency_eq`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.inValency_eq`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.inValency_eq_outValency`,
  `Cslib.Combinatorics.CoherentConfig.sum_interNum_eq_outValency`: intersection-number and
  valency regularity identities.
* `Cslib.Combinatorics.CoherentConfig.IsCoh2On.symm_of_large`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.not_isClique_of_large`: majority-color symmetry
  and half-size clique bound in homogeneous non-clique configurations.
* `Cslib.Combinatorics.CoherentConfig.IsCoh2On.walkCount_eq`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.card_colorComp_eq`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.two_le_card_colorComp`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.two_mul_card_colorComp_le`: walk-count invariance
  and uniform component sizes.
* `Cslib.Combinatorics.CoherentConfig.IsCoh2On.twin_iff`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.twinAll_iff`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.contract_deg_blocks`,
  `Cslib.Combinatorics.CoherentConfig.IsCoh2On.contract_deg_points`,
  `Cslib.Combinatorics.CoherentConfig.IsUniprimitive.exists_common`,
  `Cslib.Combinatorics.CoherentConfig.IsUniprimitive.three_le_card`: twin determination,
  contraction semiregularity, uniprimitive common neighbors, and the three-vertex lower bound.
* `Cslib.Combinatorics.CoherentConfig.ray_chaudhuri_wilson`: the Ray-Chaudhuri–Wilson inequality
  for `t`-designs (`|V|.choose s ≤ |B|`).
* `Cslib.Combinatorics.CoherentConfig.eq_of_large_clique`,
  `Cslib.Combinatorics.CoherentConfig.isTwin2_of_large_clique`: large-clique twin lemma.
* `Cslib.Combinatorics.CoherentConfig.isCoherent2_johnsonColor`,
  `Cslib.Combinatorics.CoherentConfig.isPrimitive_johnsonColor`,
  `Cslib.Combinatorics.CoherentConfig.isUniprimitive_johnsonColor`,
  `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding.isCoh2On`,
  `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding.existsUnique_perm_of_colorAut`: Johnson
  association scheme coherence, primitivity, uniprimitivity, and automorphism-group recognition
  bridge.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [Classical.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/Classical.lean),
  [RCW.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/RCW.lean),
  and [LargeClique.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Coherent/LargeClique.lean).
  Modified per Apache-2.0 Section 4(b): generalized coherent-configuration theorems to arbitrary
  color types `α`, added named `outValency` / `inValency` / `interNum` regularity identities and
  scoped `simp`/`grind` APIs, delegated Fisher's inequality in `eq_of_large_clique` to
  `CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown`, reproved `ray_chaudhuri_wilson`
  via inclusion-matrix factorization and Gottlieb's rank theorem from
  `CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion`, added two-color-class
  biregularity (`card_colorClass_out_eq`, `card_colorClass_in_eq`) and
  `IsUniprimitive.three_le_card`, and added the sharp
  Johnson-scheme recognition bridge into `Cslib.ForMathlib.SimpleGraph.JohnsonScheme`.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism].
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Sections 2.4, 2.6, 5.2, and Appendix B
  (Propositions 2.19, 2.20; Lemma 5.2; Exercises 2.15–2.18, 5.6, B.7).
* [D. K. Ray-Chaudhuri and R. M. Wilson, *On `t`-designs*][RayChaudhuriWilson1975].
* [BrouwerCohenNeumaier1989] for Johnson association schemes.
-/

public section

namespace Cslib.Combinatorics.CoherentConfig

open Finset Function
open Cslib.ForMathlib.SimpleGraph

/-! ### Valencies, intersection numbers, and regularity identities -/

section ValencyAndRegularity

variable {R α : Type*}

/-- Out-valency of `x` in color `r` within `S`: the number of `z ∈ S` with `c x z = r`. -/
def outValency [DecidableEq α] (S : Finset R) (c : R → R → α) (x : R) (r : α) : ℕ :=
  (S.filter fun z => c x z = r).card

/-- In-valency of `y` in color `r` within `S`: the number of `z ∈ S` with `c z y = r`. -/
def inValency [DecidableEq α] (S : Finset R) (c : R → R → α) (y : R) (r : α) : ℕ :=
  (S.filter fun z => c z y = r).card

/-- Intersection number `p(x, y; r, s)` within `S`: `#{z ∈ S | c x z = r ∧ c z y = s}`. -/
def interNum [DecidableEq α] (S : Finset R) (c : R → R → α) (x y : R) (r s : α) : ℕ :=
  (S.filter fun z => c x z = r ∧ c z y = s).card

/-- Unfolding `outValency`. -/
@[scoped grind =]
theorem outValency_eq_card_filter [DecidableEq α] (S : Finset R) (c : R → R → α) (x : R) (r : α) :
    outValency S c x r = (S.filter fun z => c x z = r).card := by rw [outValency]

/-- Unfolding `inValency`. -/
@[scoped grind =]
theorem inValency_eq_card_filter [DecidableEq α] (S : Finset R) (c : R → R → α) (y : R) (r : α) :
    inValency S c y r = (S.filter fun z => c z y = r).card := by rw [inValency]

/-- Unfolding `interNum`. -/
@[scoped grind =]
theorem interNum_eq_card_filter [DecidableEq α] (S : Finset R) (c : R → R → α) (x y : R)
    (r s : α) : interNum S c x y r s = (S.filter fun z => c x z = r ∧ c z y = s).card := by
  rw [interNum]

/-- Every out-valency is at most `S.card`. -/
theorem outValency_le_card [DecidableEq α] (S : Finset R) (c : R → R → α) (x : R) (r : α) :
    outValency S c x r ≤ S.card := card_filter_le _ _

scoped grind_pattern outValency_le_card => outValency S c x r

/-- Every in-valency is at most `S.card`. -/
theorem inValency_le_card [DecidableEq α] (S : Finset R) (c : R → R → α) (y : R) (r : α) :
    inValency S c y r ≤ S.card := card_filter_le _ _

scoped grind_pattern inValency_le_card => inValency S c y r

/-- Every intersection number is bounded by the corresponding out-valency. -/
theorem interNum_le_outValency [DecidableEq α] (S : Finset R) (c : R → R → α) (x y : R)
    (r s : α) : interNum S c x y r s ≤ outValency S c x r :=
  card_le_card fun _ hz => let ⟨h1, h2, _⟩ := mem_filter.mp hz; mem_filter.mpr ⟨h1, h2⟩

scoped grind_pattern interNum_le_outValency => interNum S c x y r s

/-- The sum of out-valencies over all colors from `x` equals `|S|`. -/
theorem sum_outValency_eq_card [DecidableEq α] (S : Finset R) (c : R → R → α) (x : R) :
    ∑ r ∈ S.image (c x), outValency S c x r = S.card := by
  simp only [outValency]
  exact (card_eq_sum_card_fiberwise fun z hz => mem_image_of_mem (c x) hz).symm

/-- Summing `interNum S c x y r s` over `s` recovers `outValency S c x r`. -/
theorem sum_interNum_eq_outValency [DecidableEq α] (S : Finset R) (c : R → R → α) (x y : R)
    (r : α) : ∑ s ∈ S.image (fun z => c z y), interNum S c x y r s = outValency S c x r := by
  rw [outValency, card_eq_sum_card_fiberwise (f := fun z => c z y)
    (t := S.image fun z => c z y) (fun z hz => mem_image_of_mem _ (mem_filter.mp hz).1)]
  refine sum_congr rfl fun s _ => congrArg card <| Finset.ext fun z => ?_
  simp only [mem_filter, and_assoc]

/-- Intersection numbers depend only on the pair color. -/
theorem IsCoh2On.interNum_eq [DecidableEq α] {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c)
    {x y x' y' : R} (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S)
    (h : c x y = c x' y') (r s : α) : interNum S c x y r s = interNum S c x' y' r s :=
  hc.card_filter_pred hx hy hx' hy' h (fun a b => a = r ∧ b = s)

/-- Out-degree from a vertex `z ∈ S` into a color class `{y ∈ S | c x y = r}` along color `g`
depends only on `c x z` (left biregularity of two color classes from a base point `x`). -/
theorem IsCoh2On.card_colorClass_out_eq [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) {x z z' : R} (hx : x ∈ S) (hz : z ∈ S) (hz' : z' ∈ S)
    (h : c x z = c x z') (r g : α) :
    ((S.filter fun y => c x y = r).filter fun y => c z y = g).card =
      ((S.filter fun y => c x y = r).filter fun y => c z' y = g).card := by
  classical
  let G (b : α) : Prop := ∃ p ∈ S, ∃ q ∈ S, c q p = b ∧ c p q = g
  have key (u : R) (hu : u ∈ S) :
      (S.filter fun y => c x y = r).filter (fun y => c u y = g) =
        S.filter fun y => c x y = r ∧ G (c y u) := by
    rw [filter_filter]
    exact filter_congr fun y hy => and_congr_right fun _ =>
      ⟨fun e => ⟨u, hu, y, hy, rfl, e⟩,
        fun ⟨p, hp, q, hq, e, hpq⟩ => (hc.transpose_eq hq hp hy hu e).symm.trans hpq⟩
  rw [key z hz, key z' hz']
  exact hc.card_filter_pred hx hz hx hz' h (fun a b => a = r ∧ G b)

/-- In-degree into a vertex `y ∈ S` from a color class `{z ∈ S | c x z = r}` along color `g`
depends only on `c x y` (right biregularity of two color classes from a base point `x`). -/
theorem IsCoh2On.card_colorClass_in_eq [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) {x y y' : R} (hx : x ∈ S) (hy : y ∈ S) (hy' : y' ∈ S)
    (h : c x y = c x y') (r g : α) :
    ((S.filter fun z => c x z = r).filter fun z => c z y = g).card =
      ((S.filter fun z => c x z = r).filter fun z => c z y' = g).card := by
  rw [filter_filter, filter_filter, ← interNum_eq_card_filter, ← interNum_eq_card_filter]
  exact hc.interNum_eq hx hy hx hy' h r g

/-- Out-valencies depend only on the vertex color (Helfgott–Bajpai–Dona, Exercise 2.17). -/
theorem IsCoh2On.outValency_eq [DecidableEq α] {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c)
    {x x' : R} (hx : x ∈ S) (hx' : x' ∈ S) (h : c x x = c x' x') (g : α) :
    outValency S c x g = outValency S c x' g :=
  hc.card_filter_pred hx hx hx' hx' h (fun a _ => a = g)

/-- In-valencies depend only on the vertex color. -/
theorem IsCoh2On.inValency_eq [DecidableEq α] {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c)
    {y y' : R} (hy : y ∈ S) (hy' : y' ∈ S) (h : c y y = c y' y') (g : α) :
    inValency S c y g = inValency S c y' g :=
  hc.card_filter_pred hy hy hy' hy' h (fun _ b => b = g)

/-- In a homogeneous coherent configuration, in-valencies equal out-valencies. -/
theorem IsCoh2On.inValency_eq_outValency [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (hh : IsHomog S c) {p q : R} (hp : p ∈ S) (hq : q ∈ S) (g : α) :
    inValency S c p g = outValency S c q g := by
  have h1 : ∑ u ∈ S, outValency S c u g = ∑ v ∈ S, inValency S c v g := by
    simp only [outValency, inValency, card_filter]
    exact sum_comm
  rw [sum_congr rfl fun u hu => hc.outValency_eq hu hq (isHomog_iff.mp hh u hu q hq) g,
    sum_congr rfl fun v hv => hc.inValency_eq hv hp (isHomog_iff.mp hh v hv p hp) g,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  exact (Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨p, hp⟩) h1).symm

/-- A color covering at least half the out-neighborhood in a homogeneous configuration is
symmetric. -/
theorem IsCoh2On.symm_of_large [DecidableEq α] {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c)
    (hh : IsHomog S c) {x : R} (hx : x ∈ S) {a : α} (ha : S.card ≤ 2 * outValency S c x a)
    {y z : R} (hy : y ∈ S) (hz : z ∈ S) (hyz : c y z = a) : c z y = a := by
  classical
  by_contra hne
  have hyz_ne : y ≠ z := fun h => hne (h ▸ hyz)
  have e1 : (S.filter fun w => c x w = c z y) = S.filter fun w => c w x = a := by
    refine Finset.ext fun w => ?_
    simp only [mem_filter]
    exact ⟨fun ⟨hw, h'⟩ => ⟨hw, (hc.transpose_eq hx hw hz hy h').trans hyz⟩,
      fun ⟨hw, h'⟩ => ⟨hw, hc.transpose_eq hw hx hy hz (h'.trans hyz.symm)⟩⟩
  have e2 := hc.inValency_eq_outValency hh hx hx a
  have hdisj : Disjoint (S.filter fun w => c x w = a) (S.filter fun w => c x w = c z y) :=
    disjoint_filter.mpr fun _ _ h1 h2 => hne (h2.symm.trans h1)
  have hxnot : x ∉ (S.filter fun w => c x w = a) ∪ (S.filter fun w => c x w = c z y) := by
    simp only [mem_union, mem_filter, not_or]
    exact ⟨fun ⟨_, h1⟩ => hyz_ne ((hc.diag_iff hx hx hy hz (h1.trans hyz.symm)).mp rfl),
      fun ⟨_, h2⟩ => hyz_ne.symm ((hc.diag_iff hx hx hz hy h2).mp rfl)⟩
  have h3 := card_union_of_disjoint hdisj
  have h4 := card_le_card (insert_subset hx (union_subset (filter_subset (fun w => c x w = a) S)
    (filter_subset (fun w => c x w = c z y) S)))
  rw [card_insert_of_notMem hxnot, h3, e1] at h4
  simp only [outValency, inValency] at ha e2
  omega

/-- A homogeneous coherent configuration that is not a clique has no clique on more than half of
its points (Helfgott–Bajpai–Dona, Exercise 2.15). -/
theorem IsCoh2On.not_isClique_of_large {S B : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (hh : IsHomog S c) (hS : ¬ IsClique c S) (hB : B ⊆ S)
    (hcard : S.card < 2 * B.card) : ¬ IsClique c B := by
  classical
  intro hcl
  obtain ⟨p, hp, q, hq, hpq, hcol⟩ : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
      ∀ u ∈ B, ∀ v ∈ B, u ≠ v → c p q ≠ c u v := by
    by_contra hno
    push Not at hno
    refine hS (isClique_iff.mpr fun u hu v hv u' hu' v' hv' huv hu'v' => ?_)
    obtain ⟨b₁, hb₁, b₂, hb₂, hb, e₁⟩ := hno u hu v hv huv
    obtain ⟨b₃, hb₃, b₄, hb₄, hb', e₂⟩ := hno u' hu' v' hv' hu'v'
    exact e₁.trans ((isClique_iff.mp hcl b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ hb hb').trans e₂.symm)
  set black := c p q
  have hout (b : R) (hb : b ∈ B) :
      (S.filter fun z => c b z = black) ⊆ (S \ B).filter fun z => c b z = black := fun z hz => by
    obtain ⟨hzS, hbz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzS, fun hzB => ?_⟩, hbz⟩
    have hne : b ≠ z := fun e => hpq ((hc.diag_iff hp hq (hB hb) hzS hbz.symm).mpr e)
    exact hcol b hb z hzB hne hbz.symm
  have hcount : ∑ b ∈ B, ((S \ B).filter fun z => c b z = black).card =
      ∑ z ∈ S \ B, (B.filter fun b => c b z = black).card := by
    simp only [card_filter]; exact sum_comm
  have hle1 : B.card * outValency S c p black ≤
      ∑ b ∈ B, ((S \ B).filter fun z => c b z = black).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb => by
      rw [← hc.outValency_eq (hB hb) hp (isHomog_iff.mp hh b (hB hb) p hp) black, outValency]
      exact card_le_card (hout b hb)
  have hle2 : ∑ z ∈ S \ B, (B.filter fun b => c b z = black).card ≤
      (S \ B).card * outValency S c p black := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ?_
    rw [← hc.inValency_eq_outValency hh (mem_sdiff.mp hz).1 hp black, inValency]
    exact card_le_card (filter_subset_filter _ hB)
  have hpos : 0 < outValency S c p black := card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  have h3 := Nat.le_of_mul_le_mul_right (hle1.trans (hcount ▸ hle2)) hpos
  rw [card_sdiff_of_subset hB] at h3
  omega

end ValencyAndRegularity

/-! ### Walks, components, twin determination, contraction, and uniprimitive common neighbors -/

section ComponentsAndContraction

variable {R α : Type*}

/-- Reachability in a color graph transports along same-color pairs. -/
theorem IsCoh2On.reach_of_eq {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) (r : α)
    {x y : R} (hxy : Relation.ReflTransGen (ColorAdj S c r) x y) (hx : x ∈ S) (hy : y ∈ S)
    {x' y' : R} (hx' : x' ∈ S) (hy' : y' ∈ S) (h : c x y = c x' y') :
    Relation.ReflTransGen (ColorAdj S c r) x' y' := by
  induction hxy using Relation.ReflTransGen.head_induction_on generalizing x' with
  | refl => rw [(hc.diag_iff hy hy hx' hy' h).mp rfl]
  | head hxw _ ih =>
    obtain ⟨_, hwS, hcol⟩ := colorAdj_iff.mp hxw
    obtain ⟨w', hw', h1, h2⟩ := hc.transport hx hy hx' hy' h hwS
    refine Relation.ReflTransGen.head (colorAdj_iff.mpr ⟨hx', hw', ?_⟩) (ih hwS hw' h2.symm)
    rcases hcol with e | e
    · exact Or.inl (h1.trans e)
    · exact Or.inr ((hc.transpose_eq hx hwS hx' hw' h1.symm).symm.trans e)

/-- Reachability in a color graph depends only on the pair color. -/
theorem IsCoh2On.reach_iff {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) (r : α)
    {x y x' y' : R} (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S)
    (h : c x y = c x' y') :
    Relation.ReflTransGen (ColorAdj S c r) x y ↔ Relation.ReflTransGen (ColorAdj S c r) x' y' :=
  ⟨fun h' => hc.reach_of_eq r h' hx hy hx' hy' h,
    fun h' => hc.reach_of_eq r h' hx' hy' hx hy h.symm⟩

/-- Number of walks in `S` from `x` to `y` following color sequence `rs` (`0` for `[]`). -/
def walkCount [DecidableEq α] (S : Finset R) (c : R → R → α) : List α → R → R → ℕ
  | [], _, _ => 0
  | [r], x, y => if c x y = r then 1 else 0
  | r :: r' :: rs, x, y => ∑ z ∈ S, if c x z = r then walkCount S c (r' :: rs) z y else 0

/-- Empty color sequence has zero walks. -/
@[simp, scoped grind =]
theorem walkCount_nil [DecidableEq α] (S : Finset R) (c : R → R → α) (x y : R) :
    walkCount S c [] x y = 0 := by rw [walkCount]

/-- Singleton color sequence counts direct edges of color `r`. -/
@[simp, scoped grind =]
theorem walkCount_singleton [DecidableEq α] (S : Finset R) (c : R → R → α) (r : α) (x y : R) :
    walkCount S c [r] x y = if c x y = r then 1 else 0 := by rw [walkCount]

/-- Recursive expansion of `walkCount` for color sequences of length at least two. -/
@[simp, scoped grind =]
theorem walkCount_cons_cons [DecidableEq α] (S : Finset R) (c : R → R → α) (r r' : α)
    (rs : List α) (x y : R) :
    walkCount S c (r :: r' :: rs) x y =
      ∑ z ∈ S, if c x z = r then walkCount S c (r' :: rs) z y else 0 := by rw [walkCount]

private theorem IsCoh2On.sum_colour_eq [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) {H : R → R → ℕ}
    (hH : ∀ z ∈ S, ∀ y ∈ S, ∀ z' ∈ S, ∀ y' ∈ S, c z y = c z' y' → H z y = H z' y') (r : α)
    {x y x' y' : R} (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S)
    (h : c x y = c x' y') :
    ∑ z ∈ S, (if c x z = r then H z y else 0) = ∑ z ∈ S, (if c x' z = r then H z y' else 0) := by
  classical
  let h₁ (z : R) : ℕ := if c x z = r then H z y else 0
  let h₂ (z : R) : ℕ := if c x' z = r then H z y' else 0
  set T := S.image h₁ ∪ S.image h₂
  have fib (g : R → ℕ) (hg : ∀ z ∈ S, g z ∈ T) :
      ∑ z ∈ S, g z = ∑ v ∈ T, (S.filter fun z => g z = v).card * v := by
    calc ∑ z ∈ S, g z = ∑ v ∈ T, ∑ z ∈ S with g z = v, v :=
          (sum_fiberwise_of_maps_to' hg fun v => v).symm
      _ = _ := sum_congr rfl fun _ _ => by rw [sum_const, smul_eq_mul]
  let P (v : ℕ) (a b : α) : Prop :=
    (a = r ∧ ∃ z₀ ∈ S, ∃ y₀ ∈ S, c z₀ y₀ = b ∧ H z₀ y₀ = v) ∨ (a ≠ r ∧ v = 0)
  have key (u w : R) (hw : w ∈ S) (v : ℕ) (z : R) (hz : z ∈ S) :
      ((if c u z = r then H z w else 0) = v ↔ P v (c u z) (c z w)) := by
    by_cases hr : c u z = r
    · simp only [hr, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, true_and, P]
      exact ⟨fun hv => ⟨z, hz, w, hw, rfl, hv⟩,
        fun ⟨z₀, hz₀, y₀, hy₀, e, hv⟩ => (hH z hz w hw z₀ hz₀ y₀ hy₀ e.symm).trans hv⟩
    · simp only [hr, ↓reduceIte, false_and, ne_eq, not_false_eq_true, true_and, false_or, P]
      exact eq_comm
  rw [fib h₁ (fun z hz => mem_union_left _ (mem_image_of_mem _ hz)),
    fib h₂ (fun z hz => mem_union_right _ (mem_image_of_mem _ hz))]
  refine sum_congr rfl fun v _ => congrArg (· * v) ?_
  rw [filter_congr fun z hz => key x y hy v z hz, filter_congr fun z hz => key x' y' hy' v z hz]
  exact hc.card_filter_pred hx hy hx' hy' h (P v)

/-- Walk counts with a prescribed color sequence depend only on the pair color
(Helfgott–Bajpai–Dona, Exercise 2.16(a)). -/
theorem IsCoh2On.walkCount_eq [DecidableEq α] {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c)
    (rs : List α) {x y x' y' : R} (hx : x ∈ S) (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S)
    (h : c x y = c x' y') : walkCount S c rs x y = walkCount S c rs x' y' := by
  induction rs generalizing x y x' y' with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp only [walkCount, h]
    | cons r' rs =>
      simp only [walkCount]
      exact hc.sum_colour_eq (fun _ hz _ hw _ hz' _ hw' e => ih hz hw hz' hw' e) r hx hy hx' hy' h

/-- All connected components of a color graph in a homogeneous coherent configuration have the
same cardinality (Helfgott–Bajpai–Dona, Exercise 2.16(b)). -/
theorem IsCoh2On.card_colorComp_eq [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (hh : IsHomog S c) (r : α) {x y : R} (hx : x ∈ S) (hy : y ∈ S) :
    (colorComp S c r x).card = (colorComp S c r y).card := by
  classical
  let P (a _ : α) : Prop :=
    ∃ p ∈ S, ∃ q ∈ S, c p q = a ∧ Relation.ReflTransGen (ColorAdj S c r) p q
  have key (u : R) (hu : u ∈ S) : colorComp S c r u = S.filter fun z => P (c u z) (c z u) := by
    refine Finset.ext fun z => ?_
    rw [mem_colorComp, mem_filter]
    exact ⟨fun ⟨_, huz⟩ =>
        let hz := colorComp_subset S c r u (mem_colorComp.mpr ⟨hu, huz⟩)
        ⟨hz, u, hu, z, hz, rfl, huz⟩,
      fun ⟨hz, p, hp, q, hq, e, hpq⟩ => ⟨hu, hc.reach_of_eq r hpq hp hq hu hz e⟩⟩
  rw [key x hx, key y hy]
  exact hc.card_filter_pred hx hx hy hy (isHomog_iff.mp hh x hx y hy) P

/-- Every connected component of an off-diagonal color graph has at least two vertices. -/
theorem IsCoh2On.two_le_card_colorComp [DecidableEq R] [DecidableEq α] {S : Finset R}
    {c : R → R → α} (hc : IsCoh2On S c) (hh : IsHomog S c) {r : α} (hr : r ∈ offCols S c)
    {x : R} (hx : x ∈ S) : 2 ≤ (colorComp S c r x).card := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_offCols.mp hr
  have hdeg := hc.outValency_eq hp hx (isHomog_iff.mp hh p hp x hx) (c p q)
  have hpos : 0 < outValency S c x (c p q) :=
    hdeg ▸ card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  obtain ⟨hwS, hxw_col⟩ := mem_filter.mp hw
  have hxw : x ≠ w := fun e => hpq ((hc.diag_iff hx hwS hp hq hxw_col).mp e)
  exact one_lt_card.mpr ⟨x, self_mem_colorComp hx, w,
    mem_colorComp.mpr ⟨hx, .single (colorAdj_iff.mpr ⟨hx, hwS, Or.inl hxw_col⟩)⟩, hxw⟩

/-- Every component of a disconnected color graph has at most half of the vertices. -/
theorem IsCoh2On.two_mul_card_colorComp_le [DecidableEq R] [DecidableEq α] {S : Finset R}
    {c : R → R → α} (hc : IsCoh2On S c) (hh : IsHomog S c) (r : α) {x : R}
    (hne : colorComp S c r x ≠ S) : 2 * (colorComp S c r x).card ≤ S.card := by
  by_cases hx : x ∈ S
  · obtain ⟨y, hyS, hy⟩ : ∃ y ∈ S, y ∉ colorComp S c r x := by
      by_contra h
      push Not at h
      exact hne (Subset.antisymm (colorComp_subset S c r x) h)
    have hdisj : Disjoint (colorComp S c r x) (colorComp S c r y) :=
      disjoint_left.mpr fun _ hzx hzy =>
        hy (((colorComp_eq_of_mem hzy).symm.trans (colorComp_eq_of_mem hzx)) ▸
          self_mem_colorComp hyS)
    have h1 := card_union_of_disjoint hdisj
    have h2 := card_le_card (union_subset (colorComp_subset S c r x) (colorComp_subset S c r y))
    rw [hc.card_colorComp_eq hh r hyS hx] at h1
    omega
  · have hemp : colorComp S c r x = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hy => hx (mem_colorComp.mp hy).1
    simp [hemp]

/-- Single-color twinning into a vertex fiber is determined by the pair color
(Helfgott–Bajpai–Dona, Exercise 5.6). -/
theorem IsCoh2On.twin_iff {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) (κ g : α)
    {x x' z z' : R} (hx : x ∈ S) (hx' : x' ∈ S) (hz : z ∈ S) (hz' : z' ∈ S)
    (h : c x x' = c z z') :
    (∀ y ∈ S, c y y = κ → (c x y = g ↔ c x' y = g)) ↔
      (∀ y ∈ S, c y y = κ → (c z y = g ↔ c z' y = g)) := by
  classical
  let K (a : α) : Prop := ∃ p ∈ S, ∃ q ∈ S, c p q = a ∧ c q q = κ
  let G (b : α) : Prop := ∃ p ∈ S, ∃ q ∈ S, c q p = b ∧ c p q = g
  have hK (u : R) (hu : u ∈ S) (y : R) (hy : y ∈ S) : c y y = κ ↔ K (c u y) :=
    ⟨fun e => ⟨u, hu, y, hy, rfl, e⟩,
      fun ⟨p, hp, q, hq, e, hqk⟩ => (hc.right_diag_eq hp hq hu hy e).symm.trans hqk⟩
  have hG (u : R) (hu : u ∈ S) (y : R) (hy : y ∈ S) : c u y = g ↔ G (c y u) :=
    ⟨fun e => ⟨u, hu, y, hy, rfl, e⟩,
      fun ⟨p, hp, q, hq, e, hpq⟩ => (hc.transpose_eq hq hp hy hu e).symm.trans hpq⟩
  let N (u : R) : Finset R := S.filter fun y => c y y = κ ∧ c u y = g
  have htw (u u' : R) : (∀ y ∈ S, c y y = κ → (c u y = g ↔ c u' y = g)) ↔ N u = N u' := by
    simp only [Finset.ext_iff, N, mem_filter]
    exact ⟨fun H y => ⟨fun ⟨hy, hk, hg⟩ => ⟨hy, hk, (H y hy hk).mp hg⟩,
        fun ⟨hy, hk, hg⟩ => ⟨hy, hk, (H y hy hk).mpr hg⟩⟩,
      fun H y hy hk => ⟨fun hg => ((H y).mp ⟨hy, hk, hg⟩).2.2,
        fun hg => ((H y).mpr ⟨hy, hk, hg⟩).2.2⟩⟩
  have hinter (u : R) (hu : u ∈ S) (u' : R) (hu' : u' ∈ S) :
      N u ∩ N u' = S.filter fun y => K (c u y) ∧ c u y = g ∧ G (c y u') := by
    refine Finset.ext fun y => ?_
    simp only [N, mem_inter, mem_filter]
    exact ⟨fun ⟨⟨hy, hk, hg⟩, _, _, hg'⟩ => ⟨hy, (hK u hu y hy).mp hk, hg, (hG u' hu' y hy).mp hg'⟩,
      fun ⟨hy, hk, hg, hg'⟩ =>
        let hk' := (hK u hu y hy).mpr hk
        ⟨⟨hy, hk', hg⟩, hy, hk', (hG u' hu' y hy).mpr hg'⟩⟩
  have hN (u : R) (hu : u ∈ S) : N u = S.filter fun y => K (c u y) ∧ c u y = g :=
    filter_congr fun y hy => and_congr_left' (hK u hu y hy)
  have hI : (N x ∩ N x').card = (N z ∩ N z').card := by
    rw [hinter x hx x' hx', hinter z hz z' hz']
    exact hc.card_filter_pred hx hx' hz hz' h (fun a b => K a ∧ a = g ∧ G b)
  have hNx : (N x).card = (N z).card := by
    rw [hN x hx, hN z hz]
    exact hc.card_filter_pred hx hx hz hz (hc.left_diag_eq hx hx' hz hz' h) (fun a _ => K a ∧ a = g)
  have hNx' : (N x').card = (N z').card := by
    rw [hN x' hx', hN z' hz']
    exact hc.card_filter_pred hx' hx' hz' hz' (hc.right_diag_eq hx hx' hz hz' h)
      (fun a _ => K a ∧ a = g)
  have heq (A B : Finset R) : A = B ↔ (A ∩ B).card = A.card ∧ (A ∩ B).card = B.card :=
    ⟨fun e => e ▸ ⟨by simp, by simp⟩, fun ⟨h1, h2⟩ =>
      (eq_of_subset_of_card_le inter_subset_left h1.ge).symm.trans
        (eq_of_subset_of_card_le inter_subset_right h2.ge)⟩
  rw [htw, htw, heq, heq, hI, hNx, hNx']

/-- Full twinning into a vertex fiber is determined by the pair color. -/
theorem IsCoh2On.twinAll_iff {S : Finset R} {c : R → R → α} (hc : IsCoh2On S c) (κ : α)
    {x x' z z' : R} (hx : x ∈ S) (hx' : x' ∈ S) (hz : z ∈ S) (hz' : z' ∈ S)
    (h : c x x' = c z z') :
    (∀ y ∈ S, c y y = κ → c x y = c x' y) ↔ (∀ y ∈ S, c y y = κ → c z y = c z' y) := by
  have key (u u' : R) : (∀ y ∈ S, c y y = κ → c u y = c u' y) ↔
      ∀ g, ∀ y ∈ S, c y y = κ → (c u y = g ↔ c u' y = g) :=
    ⟨fun H g y hy hk => by rw [H y hy hk], fun H y hy hk => (H (c u' y) y hy hk).mpr rfl⟩
  rw [key, key]
  exact forall_congr' fun g => hc.twin_iff κ g hx hx' hz hz' h

private theorem IsCoh2On.exists_colorComp_of_eq [DecidableEq R] [DecidableEq α] {S : Finset R}
    {c : R → R → α} (hc : IsCoh2On S c) (κ₂ red green : α) {x y x' y' : R} (hx : x ∈ S)
    (hy : y ∈ S) (hx' : x' ∈ S) (hy' : y' ∈ S) (h : c x y = c x' y')
    (hD : ∃ z ∈ colorComp (fiberOn S c κ₂) c red y, c x z = green) :
    ∃ z ∈ colorComp (fiberOn S c κ₂) c red y', c x' z = green := by
  set C₂ := fiberOn S c κ₂
  have hC₂ : IsCoh2On C₂ c := hc.subset (fiberOn_subset S c κ₂) fun a ha b hb e =>
    mem_fiberOn.mpr ⟨hb, e ▸ (mem_fiberOn.mp ha).2⟩
  obtain ⟨z, hz, hxz⟩ := hD
  obtain ⟨hyC, hyz⟩ := mem_colorComp.mp hz
  have hzC := colorComp_subset C₂ c red y hz
  have hzS := (mem_fiberOn.mp hzC).1
  obtain ⟨z', hz', h1, h2⟩ := hc.transport hx hy hx' hy' h hzS
  have hy'C : y' ∈ C₂ :=
    mem_fiberOn.mpr ⟨hy', (hc.right_diag_eq hx hy hx' hy' h).symm.trans (mem_fiberOn.mp hyC).2⟩
  have hz'C : z' ∈ C₂ :=
    mem_fiberOn.mpr ⟨hz', (hc.left_diag_eq hz' hy' hzS hy h2).trans (mem_fiberOn.mp hzC).2⟩
  have e : c y z = c y' z' := hc.transpose_eq hzS hy hz' hy' h2.symm
  exact ⟨z', mem_colorComp.mpr ⟨hy'C, hC₂.reach_of_eq red hyz hyC hzC hy'C hz'C e⟩, h1.trans hxz⟩

/-- Contraction semiregularity on the block side (Helfgott–Bajpai–Dona, Exercise 2.18). -/
theorem IsCoh2On.contract_deg_blocks [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (κ₁ κ₂ red green : α) {y y' : R} (hy : y ∈ S) (hy' : y' ∈ S)
    (hyk : c y y = κ₂) (hy'k : c y' y' = κ₂) :
    (S.filter fun x => c x x = κ₁ ∧
        ∃ z ∈ colorComp (fiberOn S c κ₂) c red y, c x z = green).card =
      (S.filter fun x => c x x = κ₁ ∧
        ∃ z ∈ colorComp (fiberOn S c κ₂) c red y', c x z = green).card := by
  classical
  let K₁ (b : α) : Prop := ∃ p ∈ S, ∃ q ∈ S, c p q = b ∧ c p p = κ₁
  let Dc (b : α) : Prop := ∃ p ∈ S, ∃ q ∈ S, c p q = b ∧
    ∃ z ∈ colorComp (fiberOn S c κ₂) c red q, c p z = green
  have key (u : R) (hu : u ∈ S) : (S.filter fun x => c x x = κ₁ ∧
      ∃ z ∈ colorComp (fiberOn S c κ₂) c red u, c x z = green) =
        S.filter fun x => K₁ (c x u) ∧ Dc (c x u) :=
    filter_congr fun x hx =>
      ⟨fun ⟨hk, hD⟩ => ⟨⟨x, hx, u, hu, rfl, hk⟩, x, hx, u, hu, rfl, hD⟩,
       fun ⟨⟨p, hp, q, hq, e, hk⟩, ⟨p', hp', q', hq', e', hD⟩⟩ =>
         ⟨(hc.left_diag_eq hp hq hx hu e).symm.trans hk,
          hc.exists_colorComp_of_eq κ₂ red green hp' hq' hx hu e' hD⟩⟩
  rw [key y hy, key y' hy']
  exact hc.card_filter_pred hy hy hy' hy' (hyk.trans hy'k.symm) (fun _ b => K₁ b ∧ Dc b)

/-- Every `red`-component in fiber `κ₂` reached from a vertex `u ∈ S` by a `green` edge contains
the same number of `green`-neighbors of `u`. -/
theorem IsCoh2On.card_colorComp_filter_eq [DecidableEq R] [DecidableEq α] {S : Finset R}
    {c : R → R → α} (hc : IsCoh2On S c) (κ₂ red green : α) {u u' y y' : R}
    (hu : u ∈ S) (hy : y ∈ fiberOn S c κ₂) (hu' : u' ∈ S) (hy' : y' ∈ S)
    (hg : c u y = green) (hg' : c u' y' = green) :
    ((colorComp (fiberOn S c κ₂) c red y).filter fun z => c u z = green).card =
      ((colorComp (fiberOn S c κ₂) c red y').filter fun z => c u' z = green).card := by
  classical
  set C₂ := fiberOn S c κ₂
  have hy'C : y' ∈ C₂ := mem_fiberOn.mpr ⟨hy',
    (hc.right_diag_eq hu (mem_fiberOn.mp hy).1 hu' hy' (hg.trans hg'.symm)).symm.trans
      (mem_fiberOn.mp hy).2⟩
  have hC₂ : IsCoh2On C₂ c := hc.subset (fiberOn_subset S c κ₂) fun a ha b hb e =>
    mem_fiberOn.mpr ⟨hb, e ▸ (mem_fiberOn.mp ha).2⟩
  let RP (b : α) : Prop :=
    ∃ p ∈ C₂, ∃ q ∈ C₂, c p q = b ∧ Relation.ReflTransGen (ColorAdj C₂ c red) p q
  have hb (a b : R) (hbC : b ∈ C₂) :
      (colorComp C₂ c red b).filter (fun z => c a z = green) =
        S.filter fun z => c a z = green ∧ RP (c z b) := by
    refine Finset.ext fun z => ?_
    simp only [mem_filter]
    exact ⟨fun ⟨hz, hgz⟩ =>
        let hzC := colorComp_subset C₂ c red b hz
        ⟨(mem_fiberOn.mp hzC).1, hgz, z, hzC, b, hbC, rfl,
          reflTransGen_colorAdj_symm (mem_colorComp.mp hz).2⟩,
      fun ⟨hzS, hgz, p, hp, q, hq, e, hpq⟩ =>
        let hzC : z ∈ C₂ := mem_fiberOn.mpr ⟨hzS,
          (hc.left_diag_eq hzS (mem_fiberOn.mp hbC).1 (mem_fiberOn.mp hp).1
            (mem_fiberOn.mp hq).1 e.symm).trans (mem_fiberOn.mp hp).2⟩
        ⟨mem_colorComp.mpr ⟨hbC,
          reflTransGen_colorAdj_symm (hC₂.reach_of_eq red hpq hp hq hzC hbC e)⟩, hgz⟩⟩
  rw [hb u y hy, hb u' y' hy'C]
  exact hc.card_filter_pred hu (mem_fiberOn.mp hy).1 hu' hy'
    (hg.trans hg'.symm) (fun a b => a = green ∧ RP b)

/-- Contraction semiregularity on the point side (Helfgott–Bajpai–Dona, Exercise 2.18). -/
theorem IsCoh2On.contract_deg_points [DecidableEq R] [DecidableEq α] {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (κ₂ red green : α) {x x' : R} (hx : x ∈ S) (hx' : x' ∈ S)
    (h : c x x = c x' x') :
    (((fiberOn S c κ₂).image (colorComp (fiberOn S c κ₂) c red)).filter
        fun B => ∃ z ∈ B, c x z = green).card =
      (((fiberOn S c κ₂).image (colorComp (fiberOn S c κ₂) c red)).filter
        fun B => ∃ z ∈ B, c x' z = green).card := by
  classical
  set C₂ := fiberOn S c κ₂
  set Bl := C₂.image (colorComp C₂ c red)
  let reached (u : R) : Finset (Finset R) := Bl.filter fun B => ∃ z ∈ B, c u z = green
  have hsplit (u : R) : (C₂.filter fun z => c u z = green).card =
      ∑ B ∈ reached u, (B.filter fun z => c u z = green).card := by
    have e : C₂.filter (fun z => c u z = green) =
        (reached u).biUnion fun B => B.filter fun z => c u z = green := by
      refine Finset.ext fun z => ?_
      simp only [mem_filter, mem_biUnion, reached, Bl, mem_image]
      exact ⟨fun ⟨hz, hg⟩ =>
          ⟨colorComp C₂ c red z, ⟨⟨z, hz, rfl⟩, z, self_mem_colorComp hz, hg⟩,
            self_mem_colorComp hz, hg⟩,
        fun ⟨_, ⟨⟨y, _, rfl⟩, _⟩, hzB, hg⟩ => ⟨colorComp_subset C₂ c red y hzB, hg⟩⟩
    rw [e, card_biUnion]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨⟨y₁, _, rfl⟩, _⟩ := (mem_filter.mp (mem_coe.mp hB₁)).imp mem_image.mp id
    obtain ⟨⟨y₂, _, rfl⟩, _⟩ := (mem_filter.mp (mem_coe.mp hB₂)).imp mem_image.mp id
    exact disjoint_left.mpr fun z hz₁ hz₂ =>
      hne ((colorComp_eq_of_mem (mem_filter.mp hz₁).1).symm.trans
        (colorComp_eq_of_mem (mem_filter.mp hz₂).1))
  have hn : (C₂.filter fun z => c x z = green).card = (C₂.filter fun z => c x' z = green).card := by
    let K₂ (a : α) : Prop := ∃ p ∈ S, ∃ q ∈ S, c p q = a ∧ c q q = κ₂
    have key (u : R) (hu : u ∈ S) : C₂.filter (fun z => c u z = green) =
        S.filter fun z => K₂ (c u z) ∧ c u z = green := by
      refine Finset.ext fun z => ?_
      simp only [C₂, mem_filter, mem_fiberOn]
      exact ⟨fun ⟨⟨hz, hk⟩, hg⟩ => ⟨hz, ⟨u, hu, z, hz, rfl, hk⟩, hg⟩,
        fun ⟨hz, ⟨p, hp, q, hq, e, hk⟩, hg⟩ =>
          ⟨⟨hz, (hc.right_diag_eq hp hq hu hz e).symm.trans hk⟩, hg⟩⟩
    rw [key x hx, key x' hx']
    exact hc.card_filter_pred hx hx hx' hx' h (fun a _ => K₂ a ∧ a = green)
  by_cases h0 : (C₂.filter fun z => c x z = green).card = 0
  · have hr0 (u : R) (hu : (C₂.filter fun z => c u z = green).card = 0) : (reached u).card = 0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun B hB => by
        obtain ⟨⟨y, _, rfl⟩, z, hz, hg⟩ := (mem_filter.mp hB).imp mem_image.mp id
        exact eq_empty_iff_forall_notMem.mp (card_eq_zero.mp hu) z
          (mem_filter.mpr ⟨colorComp_subset C₂ c red y hz, hg⟩))
    exact (hr0 x h0).trans (hr0 x' (hn ▸ h0)).symm
  · obtain ⟨y₀, hy₀⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
    obtain ⟨hy₀C, hy₀g⟩ := mem_filter.mp hy₀
    set Q := ((colorComp C₂ c red y₀).filter fun z => c x z = green).card
    have hQpos : 0 < Q := card_pos.mpr ⟨y₀, mem_filter.mpr ⟨self_mem_colorComp hy₀C, hy₀g⟩⟩
    have hcnt (u : R) (hu : u ∈ S) :
        (C₂.filter fun z => c u z = green).card = (reached u).card * Q := by
      rw [hsplit u, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun B hB => ?_
      obtain ⟨⟨y, _, rfl⟩, z, hz, hg⟩ := (mem_filter.mp hB).imp mem_image.mp id
      rw [← colorComp_eq_of_mem hz]
      exact hc.card_colorComp_filter_eq κ₂ red green hu (colorComp_subset C₂ c red y hz)
        hx (mem_fiberOn.mp hy₀C).1 hg hy₀g
    exact Nat.eq_of_mul_eq_mul_right hQpos ((hcnt x hx).symm.trans (hn.trans (hcnt x' hx')))

/-- In a uniprimitive coherent configuration, any two points share a common neighbor in the
complement of their connecting color (Helfgott–Bajpai–Dona, Exercise B.7). -/
theorem IsUniprimitive.exists_common {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (hu : IsUniprimitive S c) {x z : R} (hx : x ∈ S) (hz : z ∈ S) :
    ∃ y ∈ S, c x y ≠ c x z ∧ c y z ≠ c x z := by
  classical
  by_cases hxz : x = z
  · subst hxz
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ x := by
      by_contra! hall
      exact hu.not_isClique ((isClique_singleton c x).subset fun y hy =>
        mem_singleton.mpr (hall y hy))
    exact ⟨y, hy, fun e => hyx ((hc.diag_iff hx hy hx hx e).mpr rfl).symm,
      fun e => hyx ((hc.diag_iff hy hx hx hx e).mpr rfl)⟩
  by_contra! hcon
  set r := c x z
  have hall {p q y : R} (hp : p ∈ S) (hq : q ∈ S) (hpq : c p q = r) (hy : y ∈ S) :
      c p y = r ∨ c y q = r := by
    have e := hc.card_filter_pred hx hz hp hq hpq.symm (fun a b => a ≠ r ∧ b ≠ r)
    have h0 : (S.filter fun w => c x w ≠ r ∧ c w z ≠ r) = ∅ :=
      filter_eq_empty_iff.mpr fun w hw ⟨h1, h2⟩ => h2 (hcon w hw h1)
    rw [h0, card_empty, eq_comm, card_eq_zero, filter_eq_empty_iff] at e
    by_contra! hn
    exact e hy hn
  have hN (y : R) (hy : y ∈ S) (hyr : c x y ≠ r) :
      (S.filter fun w => c y w = r) = S.filter fun w => c x w = r :=
    (eq_of_subset_of_card_le (fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,
        (hall hx (mem_filter.mp hw).1 (mem_filter.mp hw).2 hy).resolve_left hyr⟩)
      (hc.outValency_eq hy hx (isHomog_iff.mp hu.homog y hy x hx) r).le).symm
  have hxx : c x x ≠ r := fun e => hxz ((hc.diag_iff hx hx hx hz e).mp rfl)
  have hU (q : α) (hq : q ∈ offCols S c) : q = r ∨ q = c z x := by
    by_contra! hn
    have key : ∀ y, Relation.ReflTransGen (ColorAdj S c q) x y → c x y ≠ r := fun y hy => by
      induction hy with
      | refl => exact hxx
      | @tail u v _ hab ih =>
        intro hvr
        obtain ⟨hu', hv', hadj⟩ := colorAdj_iff.mp hab
        have hvmem : v ∈ S.filter fun w => c u w = r :=
          (hN u hu' ih).symm ▸ mem_filter.mpr ⟨hv', hvr⟩
        have huv : c u v = r := (mem_filter.mp hvmem).2
        exact hadj.elim (fun e => hn.1 (e.symm.trans huv))
          (fun e => hn.2 (e.symm.trans (hc.transpose_eq hu' hv' hx hz huv)))
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_offCols.mp hq
    exact key z (hu.connected ha hb hab x hx z hz) rfl
  by_cases hrr : c z x = r
  · refine hu.not_isClique (isClique_iff.mpr fun a ha b hb a' ha' b' hb' hab ha'b' => ?_)
    have hoff (u : R) (hu' : u ∈ S) (v : R) (hv' : v ∈ S) (hne : u ≠ v) : c u v = r :=
      (hU (c u v) (mem_offCols.mpr ⟨u, hu', v, hv', hne, rfl⟩)).elim id (·.trans hrr)
    exact (hoff a ha b hb hab).trans (hoff a' ha' b' hb' ha'b').symm
  · have hsub : insert x (S.filter fun y => c x y = c z x) ⊆ S.filter fun y => c y z = r :=
      fun y hy => (mem_insert.mp hy).elim (fun h => h ▸ mem_filter.mpr ⟨hx, hcon x hx hxx⟩)
        fun hy => let ⟨hyS, hye⟩ := mem_filter.mp hy
          mem_filter.mpr ⟨hyS, hcon y hyS (hye ▸ hrr)⟩
    have hxnot : x ∉ S.filter fun y => c x y = c z x := fun h =>
      hxz ((hc.diag_iff hx hx hz hx (mem_filter.mp h).2).mp rfl).symm
    have e1 : (S.filter fun y => c x y = c z x) = S.filter fun y => c y x = r :=
      filter_congr fun y hy => ⟨fun h => hc.transpose_eq hx hy hz hx h,
        fun h => hc.transpose_eq hy hx hx hz h⟩
    have e2 := hc.inValency_eq_outValency hu.homog hx hx r
    have e3 := hc.inValency_eq_outValency hu.homog hz hx r
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hxnot, e1] at hle
    simp only [inValency, outValency] at e2 e3
    omega

/-- Every uniprimitive classical coherent configuration has at least `3` vertices. -/
theorem IsUniprimitive.three_le_card {S : Finset R} {c : R → R → α}
    (hc : IsCoh2On S c) (hu : IsUniprimitive S c) : 3 ≤ S.card := by
  classical
  obtain ⟨u, huS, v, hvS, huv⟩ : ∃ u ∈ S, ∃ v ∈ S, u ≠ v := by
    by_contra! h
    exact hu.not_isClique (isClique_iff.mpr fun u huS v hvS _ _ _ _ huv =>
      absurd (h u huS v hvS) huv)
  obtain ⟨y, hyS, hy1, hy2⟩ := hu.exists_common hc huS hvS
  have hyu : y ≠ u := fun e => hy2 (e ▸ rfl)
  have hyv : y ≠ v := fun e => hy1 (e ▸ rfl)
  have hsub : ({y, u, v} : Finset R) ⊆ S := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({y, u, v} : Finset R).card = 3 := by
    rw [card_insert_of_notMem (by simp [hyu, hyv]), card_pair huv]
  exact hcard ▸ card_le_card hsub

end ComponentsAndContraction

/-! ### The Ray-Chaudhuri–Wilson inequality -/

section RayChaudhuriWilson

open Matrix
open Cslib.ForMathlib.Finset (inclusionMatrix rank_inclusionMatrix_eq_choose)

private theorem tdesign_card_subset {P B : Type*} [DecidableEq P] [Fintype B] {V : Finset P}
    {A : B → Finset P} {t u l : ℕ} (hA : ∀ b, A b ⊆ V) (hu : ∀ b, (A b).card = u)
    (hreg : ∀ T ⊆ V, T.card = t → (univ.filter fun b => T ⊆ A b).card = l)
    {X : Finset P} (hXV : X ⊆ V) (hXt : X.card ≤ t) :
    (univ.filter fun b => X ⊆ A b).card * (u - X.card).choose (t - X.card) =
      (V.card - X.card).choose (t - X.card) * l := by
  calc (univ.filter fun b => X ⊆ A b).card * (u - X.card).choose (t - X.card)
      = ∑ b : B, ∑ W ∈ V.powersetCard t, (if X ⊆ W ∧ W ⊆ A b then 1 else 0) := by
          rw [← smul_eq_mul, ← sum_const, sum_filter]
          refine sum_congr rfl fun b _ => ?_
          by_cases hXb : X ⊆ A b
          · rw [ite_eq_left hXb, ← card_filter, ← hu b,
              ← Finset.card_powersetCard_filter_subset hXb hXt]
            exact congrArg card <| Finset.ext fun W => by
              simp only [mem_filter, mem_powersetCard]
              exact ⟨fun ⟨⟨h2, hWc⟩, h1⟩ => ⟨⟨h2.trans (hA b), hWc⟩, h1, h2⟩,
                fun ⟨⟨_, hWc⟩, h1, h2⟩ => ⟨⟨h2, hWc⟩, h1⟩⟩
          · rw [ite_eq_right hXb]
            exact (sum_eq_zero fun W _ => ite_eq_right fun ⟨h1, h2⟩ => hXb (h1.trans h2)).symm
    _ = (V.card - X.card).choose (t - X.card) * l := by
          rw [sum_comm, ← Finset.card_powersetCard_filter_subset hXV hXt, ← smul_eq_mul,
            ← sum_const, sum_filter]
          refine sum_congr rfl fun W hW => ?_
          by_cases hXW : X ⊆ W
          · simpa only [hXW, true_and, ↓reduceIte, ← card_filter] using
              hreg W (mem_powersetCard.mp hW).1 (mem_powersetCard.mp hW).2
          · simp [hXW]

private theorem sum_powerset_neg_one_pow {P : Type*} [DecidableEq P] (M : Finset P) :
    ∑ Z ∈ M.powerset, (-1 : ℚ) ^ Z.card = if M = ∅ then 1 else 0 := by
  have h := prod_one_add (s := M) (f := fun _ => (-1 : ℚ))
  rcases M.eq_empty_or_nonempty with rfl | hne <;> simp_all

private theorem card_filter_subset_subset_eq_sum {P B : Type*} [DecidableEq P] [Fintype B]
    {V S K : Finset P} {A : B → Finset P} (hA : ∀ b, A b ⊆ V) :
    ((univ.filter fun b => S ⊆ A b ∧ A b ⊆ K).card : ℚ) =
      ∑ Z ∈ (V \ K).powerset,
        (-1 : ℚ) ^ Z.card * ((univ.filter fun b => S ∪ Z ⊆ A b).card : ℚ) := by
  have hpt (b : B) : (if S ⊆ A b ∧ A b ⊆ K then (1 : ℚ) else 0) =
      ∑ Z ∈ (V \ K).powerset, (-1 : ℚ) ^ Z.card * (if S ∪ Z ⊆ A b then 1 else 0) := by
    by_cases hSb : S ⊆ A b
    · have hfilt : (V \ K).powerset.filter (fun Z => S ∪ Z ⊆ A b) = (A b ∩ (V \ K)).powerset :=
        Finset.ext fun Z => by
          simp only [mem_filter, mem_powerset, union_subset_iff, hSb, true_and, subset_inter_iff]
          tauto
      have heq : A b ∩ (V \ K) = ∅ ↔ A b ⊆ K := by
        rw [← disjoint_iff_inter_eq_empty, disjoint_left]
        exact ⟨fun h x hx => by_contra fun hxK => h hx (mem_sdiff.mpr ⟨hA b hx, hxK⟩),
          fun h x hx hx' => (mem_sdiff.mp hx').2 (h hx)⟩
      calc (if S ⊆ A b ∧ A b ⊆ K then (1 : ℚ) else 0)
          = ∑ Z ∈ (V \ K).powerset.filter (fun Z => S ∪ Z ⊆ A b), (-1 : ℚ) ^ Z.card := by
              rw [hfilt, sum_powerset_neg_one_pow]
              simp only [hSb, true_and, heq]
        _ = _ := by rw [sum_filter]; exact sum_congr rfl fun Z _ => by split_ifs <;> simp
    · simp [hSb]
  rw [← sum_boole, sum_congr rfl fun b _ => hpt b, sum_comm]
  exact sum_congr rfl fun Z _ => by rw [← mul_sum, sum_boole]

/-- **The Ray-Chaudhuri–Wilson inequality** (Helfgott–Bajpai–Dona, Proposition 2.20;
[RayChaudhuriWilson1975]): any family `A : B → Finset P` of `u`-subsets of `V` in which every
`t`-subset lies in `l ≥ 1` blocks satisfies `|V|.choose s ≤ |B|` whenever `2 * s ≤ t ≤ u` and
`s + u ≤ |V|`. -/
theorem ray_chaudhuri_wilson {P B : Type*} [DecidableEq P] [Fintype B] (V : Finset P)
    (A : B → Finset P) {s t u l : ℕ} (hA : ∀ b, A b ⊆ V) (hu : ∀ b, (A b).card = u)
    (hreg : ∀ T ⊆ V, T.card = t → (univ.filter fun b => T ⊆ A b).card = l)
    (hl : 1 ≤ l) (hst : 2 * s ≤ t) (htu : t ≤ u) (hsu : s + u ≤ V.card) :
    V.card.choose s ≤ Fintype.card B := by
  let f (k : ℕ) : ℚ :=
    (l : ℚ) * ((V.card - k).choose (t - k) : ℚ) / ((u - k).choose (t - k) : ℚ)
  have hcnt {X : Finset P} (hXV : X ⊆ V) (hXt : X.card ≤ t) :
      ((univ.filter fun b => X ⊆ A b).card : ℚ) = f X.card :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') <| by
      exact_mod_cast (tdesign_card_subset hA hu hreg hXV hXt).trans (Nat.mul_comm _ _)
  let lam : ℚ := ∑ j ∈ range (s + 1), (s.choose j : ℚ) * ((-1 : ℚ) ^ j * f (s + j))
  have hpair {S K : Finset P} (hS : S ∈ V.powersetCard s) (hK : K ∈ V.powersetCard (V.card - s))
      (hSK : S ⊆ K) : ((univ.filter fun b => S ⊆ A b ∧ A b ⊆ K).card : ℚ) = lam := by
    obtain ⟨hSV, hSc⟩ := mem_powersetCard.mp hS
    obtain ⟨hKV, hKc⟩ := mem_powersetCard.mp hK
    have hJc : (V \ K).card = s := by finset_card [hKV, hKc]
    have hlam_eq : ∑ Z ∈ (V \ K).powerset, (-1 : ℚ) ^ Z.card * f (s + Z.card) = lam := by
      rw [sum_powerset_apply_card (fun j => (-1 : ℚ) ^ j * f (s + j)), hJc]
      simp [lam]
    rw [card_filter_subset_subset_eq_sum hA, ← hlam_eq]
    refine sum_congr rfl fun Z hZ => congrArg _ ?_
    have hZJ := mem_powerset.mp hZ
    have hcard : (S ∪ Z).card = s + Z.card := by
      rw [card_union_of_disjoint ((disjoint_sdiff.mono_left hSK).mono_right hZJ), hSc]
    have hZc : Z.card ≤ s := hJc ▸ card_le_card hZJ
    rw [hcnt (union_subset hSV (hZJ.trans sdiff_subset)) (by omega), hcard]
  have hlam_ne : lam ≠ 0 := by
    obtain ⟨T, hTV, hTc⟩ := exists_subset_card_eq (by omega : t ≤ V.card)
    obtain ⟨b₀, _⟩ := card_pos.mp (hreg T hTV hTc ▸ hl : 0 < (univ.filter fun b => T ⊆ A b).card)
    obtain ⟨S₀, hS₀, hS₀c⟩ := exists_subset_card_eq (by finset_card [hu b₀] : s ≤ (A b₀).card)
    obtain ⟨J₀, hJ₀, hJ₀c⟩ := exists_subset_card_eq
      (by finset_card [hA b₀, hu b₀] : s ≤ (V \ A b₀).card)
    have hK₀ : V \ J₀ ∈ V.powersetCard (V.card - s) :=
      mem_powersetCard.mpr ⟨sdiff_subset, by finset_card [hJ₀, hJ₀c]⟩
    have hAbK : A b₀ ⊆ V \ J₀ := subset_sdiff.mpr ⟨hA b₀, disjoint_sdiff.mono_right hJ₀⟩
    rw [← hpair (mem_powersetCard.mpr ⟨hS₀.trans (hA b₀), hS₀c⟩) hK₀ (hS₀.trans hAbK)]
    exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨b₀, mem_filter.mpr ⟨mem_univ _, hS₀, hAbK⟩⟩).ne'
  let N : Matrix (V.powersetCard s) B ℚ := fun S b => if S.val ⊆ A b then 1 else 0
  let Nbar : Matrix (V.powersetCard (V.card - s)) B ℚ := fun K b => if A b ⊆ K.val then 1 else 0
  have hfac : N * Nbarᵀ = lam • inclusionMatrix ℚ V s (V.card - s) := by
    ext S K
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp_rw [Matrix.transpose_apply]
    simp only [smul_eq_mul, N, Nbar, inclusionMatrix, mul_ite, mul_one, mul_zero, ← ite_and]
    by_cases hSK : S.val ⊆ K.val
    · rw [ite_eq_left hSK]
      simpa only [and_comm, sum_boole] using hpair S.property K.property hSK
    · rw [ite_eq_right hSK]
      exact sum_eq_zero fun b _ => ite_eq_right fun ⟨h1, h2⟩ => hSK (h2.trans h1)
  calc V.card.choose s
      = (inclusionMatrix ℚ V s (V.card - s)).rank :=
        (rank_inclusionMatrix_eq_choose (F := ℚ) V (by omega) (by omega) fun j hj _ =>
          Nat.cast_ne_zero.mpr hj.ne').symm
    _ = (lam⁻¹ • (N * Nbarᵀ)).rank := by
        rw [hfac, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    _ ≤ (N * Nbarᵀ).rank := Matrix.rank_smul_le _ _
    _ ≤ N.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card B := Matrix.rank_le_card_width _

end RayChaudhuriWilson

/-! ### The large-clique twin lemma -/

section LargeClique

variable {V α : Type*} [Fintype V]

/-- Every point outside a clique vertex fiber of more than half the domain sees the entire fiber
in a single color. -/
theorem eq_of_large_clique [DecidableEq α] {c : V → V → α} (hc : IsCoherent2 c) {κ : α}
    (hC : Fintype.card V < 2 * (fiber c κ).card) (hcl : IsClique c (fiber c κ)) {x u v : V}
    (hx : c x x ≠ κ) (hu : c u u = κ) (hv : c v v = κ) : c x u = c x v := by
  classical
  by_contra hne
  have huv : u ≠ v := fun h => hne (h ▸ rfl)
  set az := c x u
  have htr (y z : V) : c z y = az ↔ c y z = c u x :=
    ⟨fun h => hc.transpose_eq h, fun h => hc.transpose_eq h⟩
  let A : {w // c w w = κ} → Finset {b // c b b = c x x} :=
    fun y => univ.filter fun b => c b.val y.val = az
  set R := (univ.filter fun z => c z u = az).card
  set L := (univ.filter fun z => c z u = az ∧ c z v = az).card
  have hr (y : {w // c w w = κ}) : (A y).card = R := by
    have e1 : (A y).card = (univ.filter fun z => c z y.val = az).card := by
      dsimp only [A]
      rw [← Fintype.card_subtype,
        Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun b => c b b = c x x) (fun z => c z y.val = az)), Fintype.card_subtype]
      exact congrArg card <| filter_congr fun z _ =>
        ⟨fun h => h.2, fun h => ⟨hc.left_diag_eq h, h⟩⟩
    rw [e1]
    exact hc.card_filter_pred (x := y.val) (y := y.val) (x' := u) (y' := u)
      (y.property.trans hu.symm) (fun _ b => b = az)
  have hl (y y' : {w // c w w = κ}) (hyy : y ≠ y') : (A y ∩ A y').card = L := by
    have e1 : (A y ∩ A y').card =
        (univ.filter fun z => c y.val z = c u x ∧ c z y'.val = az).card := by
      rw [show A y ∩ A y' = univ.filter fun b : {b // c b b = c x x} =>
          c b.val y.val = az ∧ c b.val y'.val = az by ext b; simp [A],
        ← Fintype.card_subtype,
        Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
          (fun b => c b b = c x x) (fun z => c z y.val = az ∧ c z y'.val = az)),
        Fintype.card_subtype]
      refine congrArg card <| filter_congr fun z _ => ?_
      rw [← htr]
      exact ⟨fun h => h.2, fun h => ⟨hc.left_diag_eq h.1, h⟩⟩
    have e2 : L = (univ.filter fun z => c u z = c u x ∧ c z v = az).card :=
      congrArg card <| filter_congr fun z _ => by rw [← htr]
    rw [e1, e2]
    exact hc.card_filter_pred (isClique_iff.mp hcl _ (mem_fiber.mpr y.property) _
      (mem_fiber.mpr y'.property) _ (mem_fiber.mpr hu) _ (mem_fiber.mpr hv)
      (fun h => hyy (Subtype.ext h)) huv) (fun a b => a = c u x ∧ b = az)
  have hlr : L < R := card_lt_card ⟨fun _ hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩,
    fun hsub => hne ((mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ x, rfl⟩))).2.2).symm⟩
  have hfish := Fintype.card_le_of_card_eq_of_card_inter_eq A hlr hr hl
  rw [Fintype.card_subtype, Fintype.card_subtype] at hfish
  have hfib (κ' : α) : (univ.filter fun w => c w w = κ').card = (fiber c κ').card :=
    congrArg card <| Finset.ext fun _ => by simp only [mem_filter, mem_univ, true_and, mem_fiber]
  rw [hfib κ, hfib (c x x)] at hfish
  have hdisj : Disjoint (fiber c κ) (fiber c (c x x)) :=
    disjoint_left.mpr fun _ h1 h2 => hx ((mem_fiber.mp h2).symm.trans (mem_fiber.mp h1))
  have hun := card_union_of_disjoint hdisj
  have hle := card_le_univ (fiber c κ ∪ fiber c (c x x))
  omega

/-- **The large-clique lemma** (Helfgott–Bajpai–Dona, Lemma 5.2): in a classical coherent
configuration, any clique vertex fiber `C` with `|V| < 2 * |C|` consists of pairwise twins. -/
theorem isTwin2_of_large_clique [DecidableEq V] [DecidableEq α] {c : V → V → α} (hc : IsCoherent2 c)
    {κ : α} (hC : Fintype.card V < 2 * (fiber c κ).card) (hcl : IsClique c (fiber c κ))
    {u v : V} (hu : c u u = κ) (hv : c v v = κ) : IsTwin2 c u v := by
  by_cases huv : u = v
  · exact huv ▸ IsTwin2.refl c u
  have F1 : c u u = c v v := hu.trans hv.symm
  have F2 : c u v = c v u := hcl.symm (mem_fiber.mpr hu) (mem_fiber.mpr hv) huv
  have F3 (w : V) (hwu : w ≠ u) (hwv : w ≠ v) : c w u = c w v := by
    by_cases hw : c w w = κ
    · exact isClique_iff.mp hcl w (mem_fiber.mpr hw) u (mem_fiber.mpr hu) w (mem_fiber.mpr hw) v
        (mem_fiber.mpr hv) hwu hwv
    · exact eq_of_large_clique hc hC hcl hw hu hv
  have F4 (w : V) (hwu : w ≠ u) (hwv : w ≠ v) : c u w = c v w := hc.transpose_eq (F3 w hwu hwv)
  refine isTwin2_iff.mpr fun a b => ?_
  by_cases hau : a = u <;> by_cases hav : a = v <;> by_cases hbu : b = u <;> by_cases hbv : b = v
  all_goals
    subst_vars
    try exact absurd rfl huv
  · rw [Equiv.swap_apply_left]
    exact F1.symm
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact F2.symm
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbu hbv]
    exact (F4 b hbu hbv).symm
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact F2
  · rw [Equiv.swap_apply_right]
    exact F1
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hbv]
    exact F4 b hbu hbv
  · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_left]
    exact (F3 a hau hav).symm
  · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_right]
    exact F3 a hau hav
  · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv]

end LargeClique

/-! ### Johnson association scheme recognition bridge -/

section JohnsonBridge

/-- The Johnson scheme coloring `johnsonColor m t` is a classical coherent configuration. -/
theorem isCoherent2_johnsonColor (m t : ℕ) : IsCoherent2 (johnsonColor m t) :=
  IsCoherent2.of_card_filter
    (fun {u v u' v'} h => by
      rw [← johnsonColor_eq_zero_iff (m := m) (t := t), ← johnsonColor_eq_zero_iff, h])
    (fun {u v u' v'} h => by rw [johnsonColor_comm v u, johnsonColor_comm v' u', h])
    (fun _ => by simp only [johnsonColor_self])
    (fun _ => by simp only [johnsonColor_self])
    (fun h a b => johnsonScheme_intersection_number_const h a b)

/-- The Johnson scheme coloring `johnsonColor m t` is homogeneous on `Finset.univ`. -/
theorem isHomog_johnsonColor (m t : ℕ) : IsHomog (univ : Finset (JohnsonVertex m t))
    (johnsonColor m t) :=
  isHomog_iff.mpr fun u _ v _ => by simp only [johnsonColor_self]

private theorem isPrimitive_johnsonColor_of_two_mul_lt {m t : ℕ} (hm : 2 * t + 1 ≤ m) :
    IsPrimitive (univ : Finset (JohnsonVertex m t)) (johnsonColor m t) := by
  refine ⟨isHomog_johnsonColor m t, fun {u v} _ _ hne x _ y _ => ?_⟩
  set r := johnsonColor m t u v
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => hne ((johnsonColor_eq_zero_iff u v).mp h0)
  have hrt : r ≤ t := by
    rw [show r = (u.val \ v.val).card from johnsonColor_eq_card_sdiff u v]
    exact (card_le_card sdiff_subset).trans_eq u.property
  have hstep (a b : JohnsonVertex m t) (hab : (johnsonGraph m t).Adj a b) :
      Relation.ReflTransGen (ColorAdj univ (johnsonColor m t) r) a b := by
    rw [johnsonGraph_adj_iff] at hab
    obtain ⟨sIn, hsIn_sub, hsIn_card⟩ := exists_subset_card_eq
      (show t - r ≤ (a.val ∩ b.val).card by omega)
    obtain ⟨sOut, hsOut_sub, hsOut_card⟩ := exists_subset_card_eq
      (show r ≤ (a.val ∪ b.val)ᶜ.card by finset_card [a.property, b.property])
    have hdisj : Disjoint sIn sOut := disjoint_left.mpr fun z hz1 hz2 =>
      mem_compl.mp (hsOut_sub hz2) (mem_union_left _ (mem_inter.mp (hsIn_sub hz1)).1)
    let w : JohnsonVertex m t := ⟨sIn ∪ sOut, by rw [card_union_of_disjoint hdisj]; omega⟩
    have haw : a.val ∩ w.val = sIn := Finset.ext fun z => by
      simp only [w, mem_inter, mem_union]
      exact ⟨fun ⟨hza, hz⟩ => hz.elim id fun hzo =>
          absurd (mem_union_left _ hza) (mem_compl.mp (hsOut_sub hzo)),
        fun hz => ⟨(mem_inter.mp (hsIn_sub hz)).1, Or.inl hz⟩⟩
    have hwb : w.val ∩ b.val = sIn := Finset.ext fun z => by
      simp only [w, mem_inter, mem_union]
      exact ⟨fun ⟨hz, hzb⟩ => hz.elim id fun hzo =>
          absurd (mem_union_right _ hzb) (mem_compl.mp (hsOut_sub hzo)),
        fun hz => ⟨Or.inl hz, (mem_inter.mp (hsIn_sub hz)).2⟩⟩
    have hca : johnsonColor m t a w = r := by
      rw [johnsonColor_eq_card_sdiff]
      have : (a.val \ w.val).card + (a.val ∩ w.val).card = a.val.card :=
        card_sdiff_add_card_inter a.val w.val
      rw [haw, hsIn_card, a.property] at this
      omega
    have hcb : johnsonColor m t w b = r := by
      rw [johnsonColor_eq_card_sdiff]
      have : (w.val \ b.val).card + (w.val ∩ b.val).card = w.val.card :=
        card_sdiff_add_card_inter w.val b.val
      rw [hwb, hsIn_card, w.property] at this
      omega
    exact .head (colorAdj_iff.mpr ⟨mem_univ a, mem_univ w, Or.inl hca⟩)
      (.single (colorAdj_iff.mpr ⟨mem_univ w, mem_univ b, Or.inl hcb⟩))
  obtain ⟨p⟩ := (johnsonGraph_connected (by omega : t ≤ m)).preconnected x y
  induction p with
  | nil => exact .refl
  | cons hadj _ ih => exact (hstep _ _ hadj).trans (ih (mem_univ _) (mem_univ _))

/-- The Johnson scheme `J(m, t)` is primitive away from the exceptional `m = 2 * t ≥ 4` family
(matching the sharp domain of `Cslib.ForMathlib.SimpleGraph.johnsonPermHom_surjective`). -/
theorem isPrimitive_johnsonColor {m t : ℕ} (hne : 2 ≤ t → m ≠ 2 * t) :
    IsPrimitive (univ : Finset (JohnsonVertex m t)) (johnsonColor m t) := by
  by_cases htriv : t = 0 ∨ m ≤ t
  · refine ⟨isHomog_johnsonColor m t, fun {u v} _ _ huv => absurd ?_ huv⟩
    rcases htriv with rfl | hmt
    · exact Subtype.ext ((card_eq_zero.mp u.property).trans (card_eq_zero.mp v.property).symm)
    · have hfull (w : JohnsonVertex m t) : w.val = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by finset_card [w.property])
      exact Subtype.ext ((hfull u).trans (hfull v).symm)
  · rcases eq_or_ne t 1 with rfl | ht1
    · refine ⟨isHomog_johnsonColor m 1, fun {u v} _ _ huv x _ y _ => ?_⟩
      by_cases hxy : x = y
      · exact hxy ▸ .refl
      · have h1 (a b : JohnsonVertex m 1) (hab : a ≠ b) : johnsonColor m 1 a b = 1 := by
          have hpos : 0 < johnsonColor m 1 a b :=
            Nat.pos_of_ne_zero fun h0 => hab ((johnsonColor_eq_zero_iff a b).mp h0)
          have hle : johnsonColor m 1 a b ≤ 1 := by
            rw [johnsonColor_eq_card_sdiff]
            exact (card_le_card sdiff_subset).trans_eq a.property
          omega
        exact .single (colorAdj_iff.mpr ⟨mem_univ x, mem_univ y,
          Or.inl ((h1 x y hxy).trans (h1 u v huv).symm)⟩)
    · by_cases hlo : 2 * t + 1 ≤ m
      · exact isPrimitive_johnsonColor_of_two_mul_lt hlo
      · have hne' : m ≠ 2 * t := hne (by omega)
        let φ := johnsonComplIso (m := m) (t := t) (by omega)
        have hcol (a b : JohnsonVertex m t) :
            johnsonColor m (m - t) (φ a) (φ b) = johnsonColor m t a b := by
          rw [johnsonColor_eq_card_sdiff, johnsonColor_comm a b, johnsonColor_eq_card_sdiff]
          exact congrArg card <| Finset.ext fun z => by simp [φ, and_comm]
        have hprim := isPrimitive_johnsonColor_of_two_mul_lt (m := m) (t := m - t) (by omega)
        refine ⟨isHomog_johnsonColor m t, fun {u v} _ _ huv x _ y _ => ?_⟩
        have hreach := hprim.connected (mem_univ (φ u)) (mem_univ (φ v)) (φ.injective.ne huv)
          (φ x) (mem_univ _) (φ y) (mem_univ _)
        rw [hcol u v] at hreach
        simpa only [Function.onFun, φ.symm_apply_apply] using hreach.lift
          (p := ColorAdj univ (johnsonColor m t) (johnsonColor m t u v)) φ.symm fun a b hab => by
          obtain ⟨_, _, h⟩ := colorAdj_iff.mp hab
          refine colorAdj_iff.mpr ⟨mem_univ _, mem_univ _, ?_⟩
          simpa only [← hcol, φ.apply_symm_apply] using h

/-- The Johnson scheme `J(m, t)` is not a clique whenever `2 ≤ t` and `t + 2 ≤ m`. -/
theorem not_isClique_johnsonColor {m t : ℕ} (ht : 2 ≤ t) (hm : t + 2 ≤ m) :
    ¬ IsClique (johnsonColor m t) (univ : Finset (JohnsonVertex m t)) := by
  intro hcl
  obtain ⟨s₀, -, hs₀⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin m)).card by simp; omega)
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := one_lt_card.mp (by omega : 1 < s₀.card)
  obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := one_lt_card.mp (by finset_card [hs₀] : 1 < s₀ᶜ.card)
  let u₀ : JohnsonVertex m t := ⟨s₀, hs₀⟩
  let u₁ : JohnsonVertex m t := ⟨insert b₁ (s₀.erase a₁), by finset_card [hs₀, mem_compl.mp hb₁]⟩
  let u₂ : JohnsonVertex m t :=
    ⟨insert b₂ ((insert b₁ (s₀.erase a₁)).erase a₂), by
      finset_card [hs₀, mem_compl.mp hb₁, mem_compl.mp hb₂]⟩
  have hc1 : johnsonColor m t u₀ u₁ = 1 := by
    rw [johnsonColor_eq_card_sdiff]
    change (s₀ \ insert b₁ (s₀.erase a₁)).card = 1
    finset_card [hs₀, mem_compl.mp hb₁]
  have hc2 : johnsonColor m t u₀ u₂ = 2 := by
    rw [johnsonColor_eq_card_sdiff]
    change (s₀ \ insert b₂ ((insert b₁ (s₀.erase a₁)).erase a₂)).card = 2
    finset_card [hs₀, mem_compl.mp hb₁, mem_compl.mp hb₂]
  have hne1 : u₀ ≠ u₁ := fun e => by rw [e, johnsonColor_self] at hc1; omega
  have hne2 : u₀ ≠ u₂ := fun e => by rw [e, johnsonColor_self] at hc2; omega
  have heq := isClique_iff.mp hcl u₀ (mem_univ _) u₁ (mem_univ _) u₀ (mem_univ _) u₂ (mem_univ _)
    hne1 hne2
  omega

/-- The Johnson scheme `J(m, t)` is uniprimitive whenever `2 ≤ t`, `t + 2 ≤ m`, and `m ≠ 2 * t`. -/
theorem isUniprimitive_johnsonColor {m t : ℕ} (ht : 2 ≤ t) (hm : t + 2 ≤ m) (hne : m ≠ 2 * t) :
    IsUniprimitive (univ : Finset (JohnsonVertex m t)) (johnsonColor m t) :=
  ⟨isPrimitive_johnsonColor (fun _ => hne), not_isClique_johnsonColor ht hm⟩

/-- An embedding of a binary coloring `(S, c)` as the Johnson association scheme `J(m, t)`: a
bijection `S ≃ JohnsonVertex m t` under which `c` has the exact same pair-color partition as
`johnsonColor m t`. -/
structure JohnsonEmbedding {R α : Type*} (S : Finset R) (c : R → R → α) (m t : ℕ) where
  /-- Bijection identifying `S` with the `t`-subsets of `Fin m`. -/
  equiv : S ≃ JohnsonVertex m t
  /-- Equality of colors on `S` coincides with equality of Johnson scheme colors. -/
  color_eq_iff : ∀ u v u' v' : S,
    c u.val v.val = c u'.val v'.val ↔
      johnsonColor m t (equiv u) (equiv v) = johnsonColor m t (equiv u') (equiv v')

/-- The carrier size of a `JohnsonEmbedding` is `m.choose t`. -/
theorem JohnsonEmbedding.card_eq {R α : Type*} {S : Finset R} {c : R → R → α} {m t : ℕ}
    (E : JohnsonEmbedding S c m t) : S.card = m.choose t := by
  simpa only [Fintype.card_coe, JohnsonVertex, Fintype.card_finset_len, Fintype.card_fin] using
    Fintype.card_congr E.equiv

/-- Any coloring admitting a `JohnsonEmbedding` is a classical coherent configuration on `S`. -/
theorem JohnsonEmbedding.isCoh2On {R α : Type*} {S : Finset R} {c : R → R → α} {m t : ℕ}
    (E : JohnsonEmbedding S c m t) : IsCoh2On S c := by
  have hj := (isCoherent2_johnsonColor m t).comp_equiv E.equiv
  refine isCoh2On_iff.mpr ⟨fun h => hj.diag_iff ((E.color_eq_iff _ _ _ _).mp h),
    fun h => (E.color_eq_iff _ _ _ _).mpr (hj.transpose_eq ((E.color_eq_iff _ _ _ _).mp h)),
    fun h => (E.color_eq_iff _ _ _ _).mpr (hj.left_diag_eq ((E.color_eq_iff _ _ _ _).mp h)),
    fun h => (E.color_eq_iff _ _ _ _).mpr (hj.right_diag_eq ((E.color_eq_iff _ _ _ _).mp h)),
    fun {u v u' v'} h r s => ?_⟩
  classical
  by_cases hr : ∃ a b : S, c a.val b.val = r
  · obtain ⟨a₁, b₁, rfl⟩ := hr
    by_cases hs : ∃ a b : S, c a.val b.val = s
    · obtain ⟨a₂, b₂, rfl⟩ := hs
      have hcard (x y : S) :
          Nat.card {z : S // c x.val z.val = c a₁.val b₁.val ∧ c z.val y.val = c a₂.val b₂.val} =
            Nat.card {z : S //
              johnsonColor m t (E.equiv x) (E.equiv z) =
                johnsonColor m t (E.equiv a₁) (E.equiv b₁) ∧
              johnsonColor m t (E.equiv z) (E.equiv y) =
                johnsonColor m t (E.equiv a₂) (E.equiv b₂)} :=
        Nat.card_congr <| Equiv.subtypeEquiv (.refl S) fun z =>
          and_congr (E.color_eq_iff x z a₁ b₁) (E.color_eq_iff z y a₂ b₂)
      rw [hcard u v, hcard u' v']
      exact hj.inter_card_eq ((E.color_eq_iff u v u' v').mp h) _ _
    · have hempty (x y : S) :
          IsEmpty {z : S // c x.val z.val = c a₁.val b₁.val ∧ c z.val y.val = s} :=
        ⟨fun ⟨z, _, hz⟩ => hs ⟨z, y, hz⟩⟩
      rw [Nat.card_eq_zero.mpr (Or.inl (hempty u v)), Nat.card_eq_zero.mpr (Or.inl (hempty u' v'))]
  · have hempty (x y : S) : IsEmpty {z : S // c x.val z.val = r ∧ c z.val y.val = s} :=
      ⟨fun ⟨z, hz, _⟩ => hr ⟨x, z, hz⟩⟩
    rw [Nat.card_eq_zero.mpr (Or.inl (hempty u v)), Nat.card_eq_zero.mpr (Or.inl (hempty u' v'))]

/-- Automorphism recognition for `JohnsonEmbedding`: away from the exceptional `m = 2 * t ≥ 4`
family, every color-preserving permutation of `S` is induced by a unique permutation of `Fin m`
via `Cslib.ForMathlib.SimpleGraph.johnsonPermHom`. -/
theorem JohnsonEmbedding.existsUnique_perm_of_colorAut {R α : Type*} {S : Finset R}
    {c : R → R → α} {m t : ℕ} (E : JohnsonEmbedding S c m t) (ht : 1 ≤ t) (hm : t + 1 ≤ m)
    (hne : 2 ≤ t → m ≠ 2 * t) (φ : Equiv.Perm S)
    (hφ : ∀ u v : S, c (φ u).val (φ v).val = c u.val v.val) :
    ∃! σ : Equiv.Perm (Fin m), ∀ u : S, E.equiv (φ u) = johnsonPermHom m t σ (E.equiv u) := by
  let ψEquiv : Equiv.Perm (JohnsonVertex m t) := E.equiv.symm.trans (φ.trans E.equiv)
  have hcol (x y : JohnsonVertex m t) :
      johnsonColor m t (ψEquiv x) (ψEquiv y) = johnsonColor m t x y := by
    have h1 := (E.color_eq_iff (φ (E.equiv.symm x)) (φ (E.equiv.symm y))
      (E.equiv.symm x) (E.equiv.symm y)).mp (hφ (E.equiv.symm x) (E.equiv.symm y))
    simpa only [ψEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] using h1
  let ψ : johnsonGraph m t ≃g johnsonGraph m t :=
    { toEquiv := ψEquiv
      map_rel_iff' := fun {x y} => by
        rw [← johnsonColor_eq_one_iff, ← johnsonColor_eq_one_iff, hcol] }
  let σ : Equiv.Perm (Fin m) := johnsonGraphAutMulEquiv ht hm hne ψ
  have hσ : johnsonPermHom m t σ = ψ := by
    rw [← johnsonGraphAutMulEquiv_symm_apply ht hm hne σ]
    exact (johnsonGraphAutMulEquiv ht hm hne).symm_apply_apply ψ
  refine ⟨σ, fun u => ?_, fun τ hτ => johnsonPermHom_injective ht hm ?_⟩
  · have := congrArg (fun f => f (E.equiv u)) hσ
    simpa only [ψ, ψEquiv, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply] using
      this.symm
  · refine hσ.symm ▸ RelIso.ext fun x => ?_
    have := hτ (E.equiv.symm x)
    simpa only [ψ, ψEquiv, RelIso.coe_fn_mk, Equiv.trans_apply, Equiv.apply_symm_apply] using
      this.symm

end JohnsonBridge

/-! ### Boundary witnesses (`J(5, 2)` uniprimitive and `J(4, 2)` imprimitive) -/

section Witnesses

private example :
    IsCoherent2 (johnsonColor 5 2) ∧
      IsUniprimitive (univ : Finset (JohnsonVertex 5 2)) (johnsonColor 5 2) ∧
      IsUniprimitive (univ : Finset (JohnsonVertex 5 3)) (johnsonColor 5 3) :=
  ⟨isCoherent2_johnsonColor 5 2, isUniprimitive_johnsonColor (by omega) (by omega) (by omega),
    isUniprimitive_johnsonColor (by omega) (by omega) (by omega)⟩

private example :
    IsCoherent2 (johnsonColor 4 2) ∧
      ¬ IsPrimitive (univ : Finset (JohnsonVertex 4 2)) (johnsonColor 4 2) := by
  refine ⟨isCoherent2_johnsonColor 4 2, fun hprim => ?_⟩
  let u : JohnsonVertex 4 2 := ⟨{0, 1}, by decide⟩
  let v : JohnsonVertex 4 2 := ⟨{2, 3}, by decide⟩
  let w : JohnsonVertex 4 2 := ⟨{0, 2}, by decide⟩
  have huv : johnsonColor 4 2 u v = 2 := by rw [johnsonColor_eq_card_sdiff]; decide
  have hreach := hprim.connected (mem_univ u) (mem_univ v) (by decide) u (mem_univ u) w (mem_univ w)
  have hinv : ∀ x : JohnsonVertex 4 2,
      Relation.ReflTransGen (ColorAdj univ (johnsonColor 4 2) (johnsonColor 4 2 u v)) u x →
        x = u ∨ x = v := fun x hx => by
    induction hx with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      obtain ⟨_, _, hcol⟩ := colorAdj_iff.mp hab
      have hdisj : Disjoint a.val b.val := by
        have h2 : johnsonColor 4 2 a b = 2 := hcol.elim (·.trans huv)
          (fun h => (johnsonColor_comm a b).trans (h.trans huv))
        rw [johnsonColor_eq_card_sdiff] at h2
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
        have := card_sdiff_add_card_inter a.val b.val
        have := a.property
        omega
      have hcompl : b.val = a.valᶜ := eq_of_subset_of_card_le
        (Finset.subset_compl_iff_disjoint_left.mpr hdisj)
        (by rw [card_compl, Fintype.card_fin, a.property, b.property])
      rcases ih with rfl | rfl
      · exact Or.inr (Subtype.ext (hcompl.trans (by decide)))
      · exact Or.inl (Subtype.ext (hcompl.trans (by decide)))
  rcases hinv w hreach with h | h <;> exact absurd h (by decide)

end Witnesses

end Cslib.Combinatorics.CoherentConfig
