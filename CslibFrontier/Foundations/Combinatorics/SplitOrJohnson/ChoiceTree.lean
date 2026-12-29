/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.CoherentConfig.DesignLemma
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.Sum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Choice Trees and Split-or-Johnson Output Structures

Foundational choice-tree framework for Babai's canonical reductions at multiplicative cost
([Babai2017GraphIsomorphism], Definition 4.0.4) and Split-or-Johnson output structures (reusing
`Cslib.Combinatorics.CoherentConfig.ColoredPartition` and bridging cell-based Johnson embeddings
to `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding`). Coherent Split-or-Johnson lives in
`CslibFrontier.Foundations.Combinatorics.SplitOrJohnson.Coherent`.

## Main definitions

* `ChoiceTree`: canonical choice tree (`ChoiceTree.leaf`, `ChoiceTree.node`) with `count`,
  `AllLeaves`, `Live`, `Reach`, `leaves`, `bind`, `trans`, and group action `act`.
* `CellJohnson`, `IsCellJohnson`, `SplitJohnsonOut`, `Choice`, `SplitJohnsonTree`, `ValidOut`,
  `CellJohnson.trim`, `trimOut`: Split-or-Johnson output structures over `ColoredPartition`,
  cell-based Johnson embeddings, and carrier-restricted trimming.
* `relab2`: two-argument group-action relabeling on maps `X → Y → β`.
* `addPiece`, `addPieceOut`, `withPiece`: attaching dropped pieces to partitions and choice trees.

## Main results

* `ChoiceTree.allLeaves_iff_reach`, `ChoiceTree.Live.exists_reach`, `ChoiceTree.card_leaves_le`,
  `ChoiceTree.count_bind_le`, `ChoiceTree.reach_act`, `ChoiceTree.count_act`, `ChoiceTree.act_bind`,
  `ChoiceTree.trans_bind_act`: structural, counting, and equivariance theorems.
* `IsCellJohnson.toJohnsonEmbedding`: embeds every valid `CellJohnson` into
  `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding`.
* `CellJohnson.trim_smul`, `trimOut_smul`, `IsCellJohnson.trim`, `ValidOut.trim`: trimming a
  `CellJohnson` embedding outside its carrier preserves validity and `Equiv.Perm` equivariance.
* `isColoredPartition_addPiece`, `withPiece_valid`, `withPiece_act`: dropped pieces preserve
  validity, path count, and permutation equivariance.
* `filter_smul_eq`, `image_smul_finset`, `card_filter_smul_finset`, `exists_mem_smul_finset`,
  `forall_mem_smul_finset`, `image_smul_comp`, `smul_finset_eq_map_toPerm`, `ofColoring_smul`,
  `bipTwinClass_smul`: shared pointwise `MulAction` and relabeling equivariance lemmas.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [CTree.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/CTree.lean),
  [Output.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Output.lean),
  [BipartiteBasic.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteBasic.lean),
  [Relabel.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Relabel.lean),
  and
  [Trim.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Align/Trim.lean).
  Modified per Apache-2.0 Section 4(b): reused `ColoredPartition`, `IsColoredPartition`,
  `ColoredPartition.relabel`, and `JohnsonEmbedding` directly from `CoherentConfig`; wrapped
  `Choice` as a named structure; unified two-argument relabeling into polymorphic `relab2` over
  `X → Y → β`; added the `IsCellJohnson.toJohnsonEmbedding` bridge into
  `CoherentConfig.JohnsonEmbedding`; co-located `CellJohnson.trim`/`trimOut` beside
  `CellJohnson`/`ValidOut`; and added scoped `simp`/`grind` APIs and non-vacuity boundary
  witnesses.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Definition 4.0.4 and Definition 5.1.1.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SplitOrJohnson

open Finset Pointwise Cslib.Combinatorics.CoherentConfig Cslib.ForMathlib.SimpleGraph

/-! ### Choice trees -/

/-- **Choice tree** ([Babai2017GraphIsomorphism], Definition 4.0.4): a leaf returns an output; an
internal node branches over a finite set of choices and continues. -/
inductive ChoiceTree (C O : Type*) where
  /-- Leaf returning a final output. -/
  | leaf : O → ChoiceTree C O
  /-- Branching node choosing an element of a finite set `S`. -/
  | node : Finset C → (C → ChoiceTree C O) → ChoiceTree C O

namespace ChoiceTree

variable {C C' O O' O'' : Type*}

/-- Number of root-to-leaf paths (the multiplicative cost of the choice tree). -/
@[expose] def count : ChoiceTree C O → ℕ
  | leaf _ => 1
  | node S k => ∑ c ∈ S, (k c).count

/-- Every reachable leaf satisfies `P`. -/
@[expose] def AllLeaves (P : O → Prop) : ChoiceTree C O → Prop
  | leaf o => P o
  | node S k => ∀ c ∈ S, (k c).AllLeaves P

/-- Every reachable branching node has a nonempty choice set. -/
@[expose] def Live : ChoiceTree C O → Prop
  | leaf _ => True
  | node S k => S.Nonempty ∧ ∀ c ∈ S, (k c).Live

/-- Output `o` is reached along some path in the choice tree. -/
@[expose] def Reach (o : O) : ChoiceTree C O → Prop
  | leaf o' => o' = o
  | node S k => ∃ c ∈ S, (k c).Reach o

/-- Finite set of all reachable leaves. -/
def leaves [DecidableEq O] : ChoiceTree C O → Finset O
  | leaf o => {o}
  | node S k => S.biUnion fun c => (k c).leaves

/-- Monadic continuation replacing every leaf `o` by `f o`. -/
@[expose] def bind : ChoiceTree C O → (O → ChoiceTree C O') → ChoiceTree C O'
  | leaf o, f => f o
  | node S k, f => node S fun c => (k c).bind f

/-- Change choice types along `f` (with left inverse `r`) and outputs along `h`. -/
@[expose] def trans [DecidableEq C'] (f : C → C') (r : C' → C) (h : O → O') :
    ChoiceTree C O → ChoiceTree C' O'
  | leaf o => leaf (h o)
  | node S k => node (S.image f) fun c' => (k (r c')).trans f r h

/-- Path count of a leaf is `1`. -/
@[simp, scoped grind =] theorem count_leaf (o : O) :
    (leaf o : ChoiceTree C O).count = 1 := by rw [count]

/-- Path count of a node is the sum of child path counts. -/
@[simp, scoped grind =] theorem count_node (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).count = ∑ c ∈ S, (k c).count := by rw [count]

/-- `AllLeaves` on a leaf reduces to `P o`. -/
@[simp, scoped grind =] theorem allLeaves_leaf (P : O → Prop) (o : O) :
    (leaf o : ChoiceTree C O).AllLeaves P ↔ P o := by rw [AllLeaves]

/-- `AllLeaves` on a node checks every branch in `S`. -/
@[simp, scoped grind =] theorem allLeaves_node (P : O → Prop) (S : Finset C)
    (k : C → ChoiceTree C O) :
    (node S k).AllLeaves P ↔ ∀ c ∈ S, (k c).AllLeaves P := by rw [AllLeaves]

/-- Every leaf is live. -/
@[simp, scoped grind =] theorem live_leaf (o : O) :
    (leaf o : ChoiceTree C O).Live ↔ True := by rw [Live]

/-- A node is live iff `S` is nonempty and every child in `S` is live. -/
@[simp, scoped grind =] theorem live_node (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).Live ↔ S.Nonempty ∧ ∀ c ∈ S, (k c).Live := by rw [Live]

/-- Reachability on a leaf is equality of outputs. -/
@[simp, scoped grind =] theorem reach_leaf (o o' : O) :
    (leaf o' : ChoiceTree C O).Reach o ↔ o' = o := by rw [Reach]

/-- Reachability on a node chooses a branch in `S`. -/
@[simp, scoped grind =] theorem reach_node (o : O) (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).Reach o ↔ ∃ c ∈ S, (k c).Reach o := by rw [Reach]

/-- Leaves of a leaf node. -/
@[simp, scoped grind =] theorem leaves_leaf [DecidableEq O] (o : O) :
    (leaf o : ChoiceTree C O).leaves = {o} := by rw [leaves]

/-- Leaves of a branching node. -/
@[simp, scoped grind =] theorem leaves_node [DecidableEq O] (S : Finset C)
    (k : C → ChoiceTree C O) :
    (node S k).leaves = S.biUnion fun c => (k c).leaves := by rw [leaves]

/-- Binding a leaf evaluates `f`. -/
@[simp, scoped grind =] theorem bind_leaf (o : O) (f : O → ChoiceTree C O') :
    (leaf o : ChoiceTree C O).bind f = f o := by rw [bind]

/-- Binding a node distributes across branches. -/
@[simp, scoped grind =] theorem bind_node (S : Finset C) (k : C → ChoiceTree C O)
    (f : O → ChoiceTree C O') :
    (node S k).bind f = node S fun c => (k c).bind f := by rw [bind]

/-- Transporting a leaf applies `h`. -/
@[simp, scoped grind =] theorem trans_leaf [DecidableEq C'] (f : C → C') (r : C' → C) (h : O → O')
    (o : O) : (leaf o : ChoiceTree C O).trans f r h = leaf (h o) := by rw [trans]

/-- Transporting a node maps its choice set by `f`. -/
@[simp, scoped grind =] theorem trans_node [DecidableEq C'] (f : C → C') (r : C' → C) (h : O → O')
    (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).trans f r h = node (S.image f) fun c' => (k (r c')).trans f r h := by rw [trans]

/-- `AllLeaves P t` holds iff every reachable leaf satisfies `P`. -/
theorem allLeaves_iff_reach {P : O → Prop} {t : ChoiceTree C O} :
    t.AllLeaves P ↔ ∀ o, t.Reach o → P o := by
  induction t with
  | leaf o => simp
  | node S k ih =>
    simp only [allLeaves_node, reach_node, ih]
    exact ⟨fun h o ⟨c, hc, ho⟩ => h c hc o ho, fun h c hc o ho => h o ⟨c, hc, ho⟩⟩

/-- Monotonicity of `AllLeaves` in the leaf predicate. -/
theorem AllLeaves.mono {P Q : O → Prop} (hPQ : ∀ o, P o → Q o) {t : ChoiceTree C O}
    (h : t.AllLeaves P) : t.AllLeaves Q :=
  allLeaves_iff_reach.mpr fun o ho => hPQ o (allLeaves_iff_reach.mp h o ho)

/-- Every live choice tree has at least one reachable leaf. -/
theorem Live.exists_reach {t : ChoiceTree C O} (h : t.Live) : ∃ o, t.Reach o := by
  induction t with
  | leaf o => exact ⟨o, rfl⟩
  | node S k ih =>
    obtain ⟨⟨c, hc⟩, hk⟩ := (live_node S k).mp h
    obtain ⟨o, ho⟩ := ih c (hk c hc)
    exact ⟨o, (reach_node o S k).mpr ⟨c, hc, ho⟩⟩

/-- Membership in `t.leaves` characterizes `t.Reach`. -/
@[simp, scoped grind =] theorem mem_leaves [DecidableEq O] {t : ChoiceTree C O} {o : O} :
    o ∈ t.leaves ↔ t.Reach o := by
  induction t with
  | leaf o' => simp [eq_comm]
  | node S k ih => simp [ih]

/-- The number of distinct reachable leaves is at most the path count. -/
theorem card_leaves_le [DecidableEq O] (t : ChoiceTree C O) : t.leaves.card ≤ t.count := by
  induction t with
  | leaf _ => simp
  | node S k ih =>
    rw [leaves_node, count_node]
    exact card_biUnion_le.trans (sum_le_sum fun c _ => ih c)

/-- A branching node whose children have at most `B` paths has at most `|S| * B` paths. -/
theorem count_node_le (S : Finset C) (k : C → ChoiceTree C O) {B : ℕ}
    (h : ∀ c ∈ S, (k c).count ≤ B) : (node S k).count ≤ S.card * B := by
  rw [count_node]
  calc ∑ c ∈ S, (k c).count ≤ ∑ _c ∈ S, B := sum_le_sum h
    _ = S.card * B := by rw [sum_const, smul_eq_mul]

/-- `AllLeaves` distributes across `bind`. -/
theorem allLeaves_bind {P : O' → Prop} {t : ChoiceTree C O} {f : O → ChoiceTree C O'}
    (h : t.AllLeaves fun o => (f o).AllLeaves P) : (t.bind f).AllLeaves P := by
  induction t with
  | leaf _ => exact h
  | node _ _ ih => exact fun c hc => ih c (h c hc)

/-- `Live` is preserved by `bind` when every continuation is live on reachable leaves. -/
theorem live_bind {t : ChoiceTree C O} {f : O → ChoiceTree C O'} (ht : t.Live)
    (h : t.AllLeaves fun o => (f o).Live) : (t.bind f).Live := by
  induction t with
  | leaf _ => exact h
  | node _ _ ih => exact ⟨ht.1, fun c hc => ih c (ht.2 c hc) (h c hc)⟩

/-- Multiplicative path-count bound for `bind`. -/
theorem count_bind_le {t : ChoiceTree C O} {f : O → ChoiceTree C O'} {B : ℕ}
    (h : t.AllLeaves fun o => (f o).count ≤ B) : (t.bind f).count ≤ t.count * B := by
  induction t with
  | leaf _ => simpa using h
  | node _ _ ih =>
    simp only [bind_node, count_node, sum_mul]
    exact sum_le_sum fun c hc => ih c (h c hc)

/-- Associativity of `bind`. -/
theorem bind_assoc (t : ChoiceTree C O) (f : O → ChoiceTree C O') (g : O' → ChoiceTree C O'') :
    (t.bind f).bind g = t.bind fun o => (f o).bind g := by
  induction t with
  | leaf _ => rfl
  | node _ _ ih => simp only [bind_node, ih]

/-- `AllLeaves` is preserved by `trans` when `r` is a left inverse to `f`. -/
theorem allLeaves_trans [DecidableEq C'] {f : C → C'} {r : C' → C} {h : O → O'}
    (hr : ∀ c, r (f c) = c) {P : O' → Prop} {t : ChoiceTree C O}
    (ht : t.AllLeaves fun o => P (h o)) : (t.trans f r h).AllLeaves P := by
  induction t with
  | leaf _ => exact ht
  | node _ _ ih =>
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hc'
    simpa only [hr] using ih c (ht c hc)

/-- `Live` is preserved by `trans` when `r` is a left inverse to `f`. -/
theorem live_trans [DecidableEq C'] {f : C → C'} {r : C' → C} {h : O → O'}
    (hr : ∀ c, r (f c) = c) {t : ChoiceTree C O} (ht : t.Live) : (t.trans f r h).Live := by
  induction t with
  | leaf _ => trivial
  | node _ _ ih =>
    refine ⟨ht.1.image f, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hc'
    simpa only [hr] using ih c (ht.2 c hc)

/-- `trans` preserves the path count when `r` is a left inverse to `f`. -/
theorem count_trans [DecidableEq C'] {f : C → C'} {r : C' → C} {h : O → O'}
    (hr : ∀ c, r (f c) = c) (t : ChoiceTree C O) : (t.trans f r h).count = t.count := by
  have hf : Function.Injective f := fun a b e => by rw [← hr a, e, hr]
  induction t with
  | leaf _ => rfl
  | node _ _ ih =>
    simp only [trans_node, count_node]
    rw [sum_image fun a _ b _ e => hf e]
    exact sum_congr rfl fun c _ => by rw [hr, ih]

section Act

variable {G : Type*} [Group G] [MulAction G C] [MulAction G O] [DecidableEq C]

/-- Group action on choice trees moving both choices and outputs by `g`. -/
@[expose] def act (g : G) : ChoiceTree C O → ChoiceTree C O
  | leaf o => leaf (g • o)
  | node S k => node (g • S) fun c => (k (g⁻¹ • c)).act g

/-- Action on a leaf moves its output. -/
@[simp, scoped grind =] theorem act_leaf (g : G) (o : O) :
    (leaf o : ChoiceTree C O).act g = leaf (g • o) := by rw [act]

/-- Action on a node moves its choice set and conjugates its continuation. -/
@[simp, scoped grind =] theorem act_node (g : G) (S : Finset C) (k : C → ChoiceTree C O) :
    (node S k).act g = node (g • S) fun c => (k (g⁻¹ • c)).act g := by rw [act]

/-- `act g` transports reachable leaves by `g • ·`. -/
@[simp, scoped grind =] theorem reach_act (g : G) {t : ChoiceTree C O} {o : O} :
    (t.act g).Reach (g • o) ↔ t.Reach o := by
  induction t with
  | leaf o' => simp
  | node S k ih =>
    simp only [act_node, reach_node]
    exact ⟨fun ⟨c, hc, ho⟩ => let ⟨c₀, hc₀, h⟩ := mem_smul_finset.mp hc
        ⟨c₀, hc₀, (ih c₀).mp (by rwa [← h, inv_smul_smul] at ho)⟩,
      fun ⟨c, hc, ho⟩ => ⟨g • c, smul_mem_smul_finset hc, by
        rw [inv_smul_smul]
        exact (ih c).mpr ho⟩⟩

/-- `AllLeaves` on a moved tree reduces to `P (g • ·)` on the original tree. -/
theorem allLeaves_act (g : G) {P : O → Prop} {t : ChoiceTree C O} :
    (t.act g).AllLeaves P ↔ t.AllLeaves fun o => P (g • o) := by
  rw [allLeaves_iff_reach, allLeaves_iff_reach]
  exact ⟨fun h o ho => h _ ((reach_act g).mpr ho), fun h o ho => by
    have := h (g⁻¹ • o) ((reach_act g).mp (by rwa [smul_inv_smul]))
    rwa [smul_inv_smul] at this⟩

/-- `act g` preserves liveness. -/
@[simp, scoped grind =] theorem live_act (g : G) {t : ChoiceTree C O} :
    (t.act g).Live ↔ t.Live := by
  induction t with
  | leaf o => simp
  | node S k ih =>
    simp only [act_node, live_node, smul_finset_nonempty]
    exact ⟨fun ⟨hS, h⟩ => ⟨hS, fun c hc => (ih c).mp (by
        have := h (g • c) (smul_mem_smul_finset hc); rwa [inv_smul_smul] at this)⟩,
      fun ⟨hS, h⟩ => ⟨hS, fun c hc => let ⟨c₀, hc₀, he⟩ := mem_smul_finset.mp hc
        by rw [← he, inv_smul_smul]; exact (ih c₀).mpr (h c₀ hc₀)⟩⟩

/-- `act g` preserves the path count. -/
@[simp, scoped grind =] theorem count_act (g : G) (t : ChoiceTree C O) :
    (t.act g).count = t.count := by
  induction t with
  | leaf _ => rfl
  | node S k ih =>
    simp only [act_node, count_node]
    rw [smul_finset_def, sum_image fun a _ b _ e => smul_left_cancel g e]
    exact sum_congr rfl fun c _ => by rw [inv_smul_smul, ih]

/-- Binding with a relabeled continuation commutes with `act`. -/
theorem act_bind_of_eq [MulAction G O'] (g : G) (t : ChoiceTree C O) {f f' : O → ChoiceTree C O'}
    (hf : ∀ o, f' (g • o) = (f o).act g) : (t.act g).bind f' = (t.bind f).act g := by
  induction t with
  | leaf o => exact hf o
  | node _ _ ih => simp only [bind_node, act_node, ih]

/-- Binding with an equivariant continuation commutes with `act`. -/
theorem act_bind [MulAction G O'] (g : G) (t : ChoiceTree C O) {f : O → ChoiceTree C O'}
    (hf : ∀ o, f (g • o) = (f o).act g) : (t.bind f).act g = (t.act g).bind f :=
  (act_bind_of_eq g t hf).symm

/-- Changing choice types and binding commute with group actions when the maps are equivariant. -/
theorem trans_bind_act {G' O'' : Type*} [Group G'] [MulAction G' C'] [MulAction G' O'']
    [DecidableEq C'] (g : G) (g' : G') {f : C → C'} {r : C' → C}
    (hf : ∀ c, f (g • c) = g' • f c) (hr : ∀ c', r (g'⁻¹ • c') = g⁻¹ • r c')
    {k k' : O → ChoiceTree C' O''} (hk : ∀ o, k' (g • o) = (k o).act g') (t : ChoiceTree C O) :
    ((t.act g).trans f r id).bind k' = ((t.trans f r id).bind k).act g' := by
  induction t with
  | leaf o => exact hk o
  | node S k₀ ih =>
    simp only [act_node, trans_node, bind_node]
    congr 1
    · refine Finset.ext fun c' => ?_
      simp only [mem_image, mem_smul_finset]
      constructor
      · rintro ⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩
        exact ⟨f c₀, ⟨c₀, hc₀, rfl⟩, (hf c₀).symm⟩
      · rintro ⟨_, ⟨c₀, hc₀, rfl⟩, rfl⟩
        exact ⟨g • c₀, ⟨c₀, hc₀, rfl⟩, hf c₀⟩
    · funext c'
      rw [ih, hr]

end Act

end ChoiceTree

/-! ### Split-or-Johnson output structures, actions, and `JohnsonEmbedding` bridge -/

section Outputs

variable {V α : Type*}

/-- `Equiv.Perm V` acts on `ColoredPartition V α` via `ColoredPartition.relabel`. -/
instance : MulAction (Equiv.Perm V) (ColoredPartition V α) where
  smul σ p := p.relabel σ
  one_smul p := ColoredPartition.relabel_one p
  mul_smul σ τ p := ColoredPartition.relabel_mul σ τ p

/-- Unfolding `Equiv.Perm` action on `ColoredPartition` colors. -/
@[simp, scoped grind =] theorem smul_coloredPartition_col (σ : Equiv.Perm V)
    (p : ColoredPartition V α) (v : V) : (σ • p).col v = p.col (σ⁻¹ • v) :=
  ColoredPartition.relabel_col σ p v

/-- Unfolding `Equiv.Perm` action on `ColoredPartition` blocks. -/
@[simp, scoped grind =] theorem smul_coloredPartition_blk [DecidableEq V] (σ : Equiv.Perm V)
    (p : ColoredPartition V α) (v : V) : (σ • p).blk v = σ • p.blk (σ⁻¹ • v) := by
  rw [show (σ • p).blk v = (p.relabel σ).blk v from rfl, ColoredPartition.relabel_blk,
    map_eq_image, smul_finset_def]
  rfl

/-- `IsColoredPartition` is invariant under the `Equiv.Perm` action. -/
@[simp] theorem isColoredPartition_smul_iff [DecidableEq V] {S : Finset V} {t : ℕ}
    (σ : Equiv.Perm V) (p : ColoredPartition V α) :
    IsColoredPartition (σ • S) t (σ • p) ↔ IsColoredPartition S t p := by
  rw [show σ • S = S.map σ.toEmbedding by rw [map_eq_image, smul_finset_def]; rfl]
  exact isColoredPartition_relabel_iff σ p

/-- Monotonicity of `IsColoredPartition` in the block-size threshold `t`. -/
theorem IsColoredPartition.mono {S : Finset V} {k t : ℕ} {p : ColoredPartition V α}
    (hp : IsColoredPartition S k p) (hkt : k ≤ t) : IsColoredPartition S t p :=
  ⟨hp.mem_blk, hp.blk_sub, hp.blk_eq, hp.col_eq, hp.card_eq, hp.admissible,
    fun v hv => (hp.card_le v hv).trans hkt⟩

/-- A cell-based Johnson embedding: `embed` identifies `carrier` with the `subsetSize`-subsets of
a family `cells` of nonempty pairwise disjoint ideal-point cells. -/
@[ext] structure CellJohnson (α : Type*) where
  /-- Subset of vertices carrying the embedded Johnson scheme. -/
  carrier : Finset α
  /-- Family of ideal-point cells forming the Johnson ground set. -/
  cells : Finset (Finset α)
  /-- Subset size `s` of the embedded Johnson scheme `J(|cells|, s)`. -/
  subsetSize : ℕ
  /-- Embedding sending each vertex of `carrier` to its `subsetSize`-subset of `cells`. -/
  embed : α → Finset (Finset α)

/-- Validity predicate for a cell-based Johnson scheme embedded in `V` on more than `t` points. -/
structure IsCellJohnson [DecidableEq α] (V : Finset α) (t : ℕ) (J : CellJohnson α) : Prop where
  /-- The carrier lies in `V`. -/
  carrier_subset : J.carrier ⊆ V
  /-- The carrier has strictly more than `t` points. -/
  threshold_lt_card : t < J.carrier.card
  /-- The subset size is at least `2`. -/
  two_le_subsetSize : 2 ≤ J.subsetSize
  /-- The subset size is at most half the number of cells. -/
  two_mul_subsetSize_le : 2 * J.subsetSize ≤ J.cells.card
  /-- Every cell is nonempty. -/
  cells_nonempty : ∀ a ∈ J.cells, a.Nonempty
  /-- Distinct cells are pairwise disjoint. -/
  cells_disjoint : ∀ a ∈ J.cells, ∀ b ∈ J.cells, a ≠ b → Disjoint a b
  /-- Every carrier point maps to a `subsetSize`-subset of `cells`. -/
  maps_to : ∀ v ∈ J.carrier, J.embed v ∈ J.cells.powersetCard J.subsetSize
  /-- `embed` is injective on `carrier`. -/
  injOn : ∀ v ∈ J.carrier, ∀ w ∈ J.carrier, J.embed v = J.embed w → v = w
  /-- `embed` surjects onto all `subsetSize`-subsets of `cells`. -/
  surjOn : ∀ T ∈ J.cells.powersetCard J.subsetSize, ∃ v ∈ J.carrier, J.embed v = T

/-- Enlarging the ambient vertex set preserves `IsCellJohnson`. -/
theorem IsCellJohnson.mono [DecidableEq α] {W V : Finset α} {t : ℕ} {J : CellJohnson α}
    (h : IsCellJohnson W t J) (hWV : W ⊆ V) : IsCellJohnson V t J :=
  { h with carrier_subset := h.carrier_subset.trans hWV }

/-- Every valid `CellJohnson` induces a `Cslib.Combinatorics.CoherentConfig.JohnsonEmbedding` for
its symmetric-difference distance coloring `fun u v => (J.embed u \ J.embed v).card`. -/
theorem IsCellJohnson.toJohnsonEmbedding [DecidableEq α] {V : Finset α} {t : ℕ}
    {J : CellJohnson α} (h : IsCellJohnson V t J) :
    Nonempty (JohnsonEmbedding J.carrier (fun u v => (J.embed u \ J.embed v).card)
      J.cells.card J.subsetSize) := by
  let e : J.cells ≃ Fin J.cells.card := J.cells.equivFin
  have he_inj : Function.Injective fun i : Fin J.cells.card => (e.symm i).val :=
    fun _ _ hij => e.symm.injective (Subtype.ext hij)
  let toV (u : J.carrier) : JohnsonVertex J.cells.card J.subsetSize :=
    ⟨univ.filter fun i => (e.symm i).val ∈ J.embed u.val, by
      have himg : (univ.filter fun i : Fin J.cells.card => (e.symm i).val ∈ J.embed u.val).image
          (fun i => (e.symm i).val) = J.embed u.val := Finset.ext fun c => by
        simp only [mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨_, hi, hc⟩ => hc ▸ hi, fun hc =>
          ⟨e ⟨c, (mem_powersetCard.mp (h.maps_to u.val u.property)).1 hc⟩, by simp [hc]⟩⟩
      rw [← card_image_of_injective _ he_inj, himg]
      exact (mem_powersetCard.mp (h.maps_to u.val u.property)).2⟩
  have hmem (u : J.carrier) (i : Fin J.cells.card) :
      i ∈ (toV u).val ↔ (e.symm i).val ∈ J.embed u.val := by simp [toV]
  have hbij : Function.Bijective toV := by
    refine ⟨fun u v huv => Subtype.ext (h.injOn u.val u.property v.val v.property
        (Finset.ext fun c => ⟨fun hu => ?_, fun hv => ?_⟩)), fun T => ?_⟩
    · have hc := (mem_powersetCard.mp (h.maps_to u.val u.property)).1 hu
      simpa [hmem] using (congrArg (fun S : JohnsonVertex _ _ => e ⟨c, hc⟩ ∈ S.val) huv).mp
        ((hmem u (e ⟨c, hc⟩)).mpr (by simpa using hu))
    · have hc := (mem_powersetCard.mp (h.maps_to v.val v.property)).1 hv
      simpa [hmem] using (congrArg (fun S : JohnsonVertex _ _ => e ⟨c, hc⟩ ∈ S.val) huv).mpr
        ((hmem v (e ⟨c, hc⟩)).mpr (by simpa using hv))
    · let T' := T.val.image fun i => (e.symm i).val
      have hT' : T' ∈ J.cells.powersetCard J.subsetSize := mem_powersetCard.mpr
        ⟨fun _ ha => let ⟨i, _, hi⟩ := mem_image.mp ha; hi ▸ (e.symm i).property,
         by rw [card_image_of_injective _ he_inj, T.property]⟩
      obtain ⟨v, hv, hfv⟩ := h.surjOn T' hT'
      refine ⟨⟨v, hv⟩, Subtype.ext (Finset.ext fun i => ?_)⟩
      rw [hmem, hfv]
      simpa only [T', mem_image] using
        ⟨fun ⟨j, hj, hje⟩ => he_inj hje ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  refine ⟨⟨Equiv.ofBijective toV hbij, fun u v u' v' => ?_⟩⟩
  have hcol (a b : J.carrier) :
      johnsonColor J.cells.card J.subsetSize (toV a) (toV b) =
        (J.embed a.val \ J.embed b.val).card := by
    rw [johnsonColor_eq_card_sdiff]
    have himg : ((toV a).val \ (toV b).val).image (fun i => (e.symm i).val) =
        J.embed a.val \ J.embed b.val := Finset.ext fun c => by
      simp only [mem_image, mem_sdiff, hmem]
      exact ⟨fun ⟨_, ⟨ha, hb⟩, hc⟩ => hc ▸ ⟨ha, hb⟩, fun ⟨ha, hb⟩ =>
        ⟨e ⟨c, (mem_powersetCard.mp (h.maps_to a.val a.property)).1 ha⟩, by simp [ha, hb]⟩⟩
    rw [← himg, card_image_of_injective _ he_inj]
  simp only [Equiv.ofBijective_apply, hcol]

/-- `Equiv.Perm α` acts on `CellJohnson α` by pointwise transport. -/
instance [DecidableEq α] : MulAction (Equiv.Perm α) (CellJohnson α) where
  smul σ J := ⟨σ • J.carrier, σ • J.cells, J.subsetSize, fun v => σ • J.embed (σ⁻¹ • v)⟩
  one_smul J := by
    change CellJohnson.mk _ _ _ _ = J
    simp only [inv_one, one_smul]
  mul_smul σ τ J := by
    change CellJohnson.mk _ _ _ _ =
      CellJohnson.mk (σ • τ • J.carrier) (σ • τ • J.cells) J.subsetSize
        (fun v => σ • τ • J.embed (τ⁻¹ • σ⁻¹ • v))
    simp only [mul_inv_rev, mul_smul]

/-- Projection of `Equiv.Perm` action on `CellJohnson.carrier`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_carrier [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) : (σ • J).carrier = σ • J.carrier := rfl

/-- Projection of `Equiv.Perm` action on `CellJohnson.cells`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_cells [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) : (σ • J).cells = σ • J.cells := rfl

/-- Projection of `Equiv.Perm` action on `CellJohnson.subsetSize`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_subsetSize [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) : (σ • J).subsetSize = J.subsetSize := rfl

/-- Projection of `Equiv.Perm` action on `CellJohnson.embed`. -/
@[simp, scoped grind =] theorem CellJohnson.smul_embed [DecidableEq α] (σ : Equiv.Perm α)
    (J : CellJohnson α) (v : α) : (σ • J).embed v = σ • J.embed (σ⁻¹ • v) := rfl

/-- The two outcomes of Split-or-Johnson: a colored `t`-partition or a cell-based Johnson
embedding. -/
abbrev SplitJohnsonOut (α : Type*) := ColoredPartition α ℕ ⊕ CellJohnson α

/-- A choice recorded at an internal node of Split-or-Johnson: a finite list of points and cells. -/
@[ext] structure Choice (α : Type*) where
  /-- Ordered list of chosen points and ideal-point cells. -/
  entries : List (α ⊕ Finset α)
  deriving DecidableEq

/-- `Equiv.Perm α` acts entrywise on `Choice α`. -/
instance [DecidableEq α] : MulAction (Equiv.Perm α) (Choice α) where
  smul σ ch := ⟨ch.entries.map (σ • ·)⟩
  one_smul ch := by
    change Choice.mk _ = ch
    simp only [one_smul, List.map_id_fun']
    rfl
  mul_smul σ τ ch := by
    change Choice.mk (ch.entries.map ((σ * τ) • ·)) =
      Choice.mk ((ch.entries.map (τ • ·)).map (σ • ·))
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun a _ => mul_smul σ τ a

/-- Unfolding `Equiv.Perm` action on `Choice.entries`. -/
@[simp, scoped grind =] theorem Choice.smul_entries [DecidableEq α] (σ : Equiv.Perm α)
    (ch : Choice α) : (σ • ch).entries = ch.entries.map (σ • ·) := rfl

/-- Choice trees returned by Split-or-Johnson. -/
abbrev SplitJohnsonTree (α : Type*) := ChoiceTree (Choice α) (Option (SplitJohnsonOut α))

/-- Validity of a leaf of Split-or-Johnson on `V` with threshold `t`. -/
@[expose] def ValidOut [DecidableEq α] (V : Finset α) (t : ℕ) : Option (SplitJohnsonOut α) → Prop
  | some (Sum.inl p) => IsColoredPartition V t p
  | some (Sum.inr J) => IsCellJohnson V t J
  | none => False

/-- `ValidOut` on a partition leaf. -/
@[simp, scoped grind =] theorem validOut_inl [DecidableEq α] (V : Finset α) (t : ℕ)
    (p : ColoredPartition α ℕ) : ValidOut V t (some (Sum.inl p)) ↔ IsColoredPartition V t p := by
  rw [ValidOut]

/-- `ValidOut` on a Johnson leaf. -/
@[simp, scoped grind =] theorem validOut_inr [DecidableEq α] (V : Finset α) (t : ℕ)
    (J : CellJohnson α) : ValidOut V t (some (Sum.inr J)) ↔ IsCellJohnson V t J := by
  rw [ValidOut]

/-- `ValidOut` rejects `none`. -/
@[simp, scoped grind =] theorem validOut_none [DecidableEq α] (V : Finset α) (t : ℕ) :
    ValidOut V t none ↔ False := by rw [ValidOut]

/-- Relabel a two-argument map `c : X → Y → β` by a group element `g`. -/
def relab2 {G X Y β : Type*} [Group G] [MulAction G X] [MulAction G Y] (g : G) (c : X → Y → β) :
    X → Y → β :=
  fun x y => c (g⁻¹ • x) (g⁻¹ • y)

/-- Pointwise evaluation of `relab2`. -/
theorem relab2_apply {G X Y β : Type*} [Group G] [MulAction G X] [MulAction G Y] (g : G)
    (c : X → Y → β) (x : X) (y : Y) : relab2 g c x y = c (g⁻¹ • x) (g⁻¹ • y) := by
  rw [relab2]

/-- Evaluating `relab2` on moved inputs recovers the original value. -/
@[simp, scoped grind =] theorem relab2_smul {G X Y β : Type*} [Group G] [MulAction G X]
    [MulAction G Y] (g : G) (c : X → Y → β) (x : X) (y : Y) :
    relab2 g c (g • x) (g • y) = c x y := by
  simp only [relab2, inv_smul_smul]

/-- Relabeling by `1` is the identity. -/
@[simp, scoped grind =] theorem relab2_one {G X Y β : Type*} [Group G] [MulAction G X]
    [MulAction G Y] (c : X → Y → β) : relab2 (1 : G) c = c := by
  funext x y
  simp only [relab2, inv_one, one_smul]

/-- Relabeling distributes over group multiplication. -/
@[simp, scoped grind =] theorem relab2_mul {G X Y β : Type*} [Group G] [MulAction G X]
    [MulAction G Y] (g h : G) (c : X → Y → β) :
    relab2 (g * h) c = relab2 g (relab2 h c) := by
  funext x y
  simp only [relab2, mul_inv_rev, mul_smul]

end Outputs

/-! ### Trimming Johnson embeddings -/

section Trim

variable {α : Type*} [DecidableEq α]

/-- Trim a `CellJohnson` embedding so that `embed v = ∅` whenever `v ∉ carrier`. -/
def CellJohnson.trim (J : CellJohnson α) : CellJohnson α where
  carrier := J.carrier
  cells := J.cells
  subsetSize := J.subsetSize
  embed v := if v ∈ J.carrier then J.embed v else ∅

/-- Unfolding `CellJohnson.trim` on `carrier`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_carrier (J : CellJohnson α) :
    J.trim.carrier = J.carrier := by rw [CellJohnson.trim]

/-- Unfolding `CellJohnson.trim` on `cells`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_cells (J : CellJohnson α) :
    J.trim.cells = J.cells := by rw [CellJohnson.trim]

/-- Unfolding `CellJohnson.trim` on `subsetSize`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_subsetSize (J : CellJohnson α) :
    J.trim.subsetSize = J.subsetSize := by rw [CellJohnson.trim]

/-- Unfolding `CellJohnson.trim` on `embed`. -/
@[simp, scoped grind =] theorem CellJohnson.trim_embed (J : CellJohnson α) (v : α) :
    J.trim.embed v = if v ∈ J.carrier then J.embed v else ∅ := by rw [CellJohnson.trim]

/-- Trim Johnson leaves while leaving partition leaves and `none` unchanged. -/
@[expose] def trimOut : Option (SplitJohnsonOut α) → Option (SplitJohnsonOut α)
  | some (.inr J) => some (.inr J.trim)
  | o => o

/-- `trimOut` preserves `none`. -/
@[simp, scoped grind =] theorem trimOut_none : trimOut (none : Option (SplitJohnsonOut α)) = none :=
  rfl

/-- `trimOut` preserves partition leaves. -/
@[simp, scoped grind =] theorem trimOut_inl (p : ColoredPartition α ℕ) :
    trimOut (some (.inl p)) = some (.inl p) := rfl

/-- `trimOut` trims Johnson leaves. -/
@[simp, scoped grind =] theorem trimOut_inr (J : CellJohnson α) :
    trimOut (some (.inr J)) = some (.inr J.trim) := rfl

/-- Trimming a `CellJohnson` commutes with `Equiv.Perm α`. -/
theorem CellJohnson.trim_smul (σ : Equiv.Perm α) (J : CellJohnson α) :
    (σ • J).trim = σ • J.trim := by
  refine CellJohnson.ext (by simp) (by simp) (by simp) (funext fun v => ?_)
  simp only [trim_embed, smul_carrier, smul_embed, ← inv_smul_mem_iff]
  split_ifs
  · rfl
  · exact (smul_finset_empty σ).symm

/-- `trimOut` commutes with `Equiv.Perm α`. -/
theorem trimOut_smul (σ : Equiv.Perm α) (o : Option (SplitJohnsonOut α)) :
    trimOut (σ • o) = σ • trimOut o := by
  rcases o with _ | p | J
  · rfl
  · rfl
  · simp only [Option.smul_some, Sum.smul_inr, trimOut_inr, CellJohnson.trim_smul]

/-- Trimming preserves `IsCellJohnson`. -/
theorem IsCellJohnson.trim {V : Finset α} {t : ℕ} {J : CellJohnson α}
    (h : IsCellJohnson V t J) : IsCellJohnson V t J.trim where
  carrier_subset := by rw [CellJohnson.trim_carrier]; exact h.carrier_subset
  threshold_lt_card := by rw [CellJohnson.trim_carrier]; exact h.threshold_lt_card
  two_le_subsetSize := by rw [CellJohnson.trim_subsetSize]; exact h.two_le_subsetSize
  two_mul_subsetSize_le := by
    rw [CellJohnson.trim_subsetSize, CellJohnson.trim_cells]
    exact h.two_mul_subsetSize_le
  cells_nonempty := by rw [CellJohnson.trim_cells]; exact h.cells_nonempty
  cells_disjoint := by rw [CellJohnson.trim_cells]; exact h.cells_disjoint
  maps_to v hv := by
    rw [CellJohnson.trim_carrier] at hv
    rw [CellJohnson.trim_embed, CellJohnson.trim_cells, CellJohnson.trim_subsetSize,
      ite_eq_left hv]
    exact h.maps_to v hv
  injOn v hv w hw he := by
    rw [CellJohnson.trim_carrier] at hv hw
    rw [CellJohnson.trim_embed, CellJohnson.trim_embed, ite_eq_left hv, ite_eq_left hw] at he
    exact h.injOn v hv w hw he
  surjOn T hT := by
    rw [CellJohnson.trim_cells, CellJohnson.trim_subsetSize] at hT
    obtain ⟨v, hv, hfv⟩ := h.surjOn T hT
    exact ⟨v, by rwa [CellJohnson.trim_carrier],
      by rw [CellJohnson.trim_embed, ite_eq_left hv, hfv]⟩

/-- Trimming preserves `ValidOut`. -/
theorem ValidOut.trim {V : Finset α} {t : ℕ} {o : Option (SplitJohnsonOut α)}
    (h : ValidOut V t o) : ValidOut V t (trimOut o) := by
  rcases o with _ | p | J
  · exact h
  · exact h
  · exact IsCellJohnson.trim h

end Trim

/-! ### Pointwise group-action and relabeling helpers -/

section PointwiseRelabel

/-- Filtering a translated `Finset` by `p` agrees with translating the filter by the pulled-back
predicate `q`. -/
theorem filter_smul_eq {G X : Type*} [Group G] [MulAction G X] [DecidableEq X] (g : G)
    (S : Finset X) {p q : X → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p (g • x) ↔ q x) : (g • S).filter p = g • S.filter q := by
  ext x
  rw [mem_filter, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_filter, ← h, smul_inv_smul]

/-- Image of a translated `Finset` along `f` equals the image along `x ↦ f (g • x)`. -/
theorem image_smul_finset {G X β : Type*} [SMul G X] [DecidableEq X] [DecidableEq β] (g : G)
    (S : Finset X) (f : X → β) : (g • S).image f = S.image fun x => f (g • x) := by
  rw [smul_finset_def, image_image]
  rfl

/-- Cardinality of a filtered translated `Finset` equals the cardinality of the pulled-back
filter. -/
theorem card_filter_smul_finset {G X : Type*} [Group G] [MulAction G X] [DecidableEq X] (g : G)
    (S : Finset X) (p : X → Prop) [DecidablePred p] :
    ((g • S).filter p).card = (S.filter fun x => p (g • x)).card := by
  rw [filter_smul_eq g S (fun _ => Iff.rfl), card_smul_finset]

/-- Existential quantification over a translated `Finset` pulls back to `S`. -/
theorem exists_mem_smul_finset {G X : Type*} [SMul G X] [DecidableEq X] {g : G} {S : Finset X}
    {p : X → Prop} : (∃ x ∈ g • S, p x) ↔ ∃ x ∈ S, p (g • x) :=
  ⟨fun ⟨_, hx, h⟩ =>
      let ⟨x, hx, he⟩ := mem_smul_finset.mp hx
      ⟨x, hx, he ▸ h⟩,
    fun ⟨x, hx, h⟩ => ⟨g • x, smul_mem_smul_finset hx, h⟩⟩

/-- Universal quantification over a translated `Finset` pulls back to `S`. -/
theorem forall_mem_smul_finset {G X : Type*} [SMul G X] [DecidableEq X] {g : G} {S : Finset X}
    {p : X → Prop} : (∀ x ∈ g • S, p x) ↔ ∀ x ∈ S, p (g • x) :=
  ⟨fun h _ hx => h _ (smul_mem_smul_finset hx),
    fun h _ hx =>
      let ⟨x, hx, he⟩ := mem_smul_finset.mp hx
      he ▸ h x hx⟩

/-- Image of a `Finset` under `x ↦ g • f x` equals the translated image `g • S.image f`. -/
theorem image_smul_comp {G X β : Type*} [SMul G β] [DecidableEq β] (g : G) (S : Finset X)
    (f : X → β) : S.image (fun x => g • f x) = g • S.image f := by
  rw [smul_finset_def, image_image]
  rfl

/-- Pointwise translation of a `Finset` by a group element equals `Finset.map` along
`MulAction.toPerm`. -/
theorem smul_finset_eq_map_toPerm {G X : Type*} [Group G] [MulAction G X] [DecidableEq X] (g : G)
    (S : Finset X) : g • S = S.map (MulAction.toPerm g).toEmbedding := by
  rw [map_eq_image, smul_finset_def]
  rfl

/-- `ColoredPartition.ofColoring` commutes with permutation relabeling. -/
theorem ofColoring_smul {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : Equiv.Perm α)
    (S : Finset α) {f f' : α → β} (hf : ∀ y, f' (σ • y) = f y) :
    ColoredPartition.ofColoring (σ • S) f' = σ • ColoredPartition.ofColoring S f := by
  have hfe : f' = fun v => f (σ.symm v) := funext fun v => by
    have := hf (σ⁻¹ • v)
    rwa [smul_inv_smul] at this
  rw [hfe, smul_finset_eq_map_toPerm]
  exact (ColoredPartition.ofColoring_relabel S f σ).symm

/-- Bipartite twin classes commute with simultaneous group actions preserving adjacency. -/
theorem bipTwinClass_smul {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {G : Type*} [Group G] [MulAction G X] [MulAction G Y] (g : G) (V₁ : Finset X) (V₂ : Finset Y)
    {A A' : X → Y → Bool} (hA : ∀ a b, A' (g • a) (g • b) = A a b) (x : X) :
    bipTwinClass (g • V₁) (g • V₂) A' (g • x) = g • bipTwinClass V₁ V₂ A x := by
  ext y
  rw [mem_bipTwinClass, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_bipTwinClass]
  refine and_congr_right fun _ => ?_
  rw [forall_mem_smul_finset]
  exact forall₂_congr fun s _ => by rw [hA, ← hA (g⁻¹ • y) s, smul_inv_smul]

end PointwiseRelabel

/-! ### Dropped pieces -/

section Pieces

variable {α : Type*} [DecidableEq α]

/-- Prepend a dropped set `D` as a new color class `0` consisting of a single block `D`. -/
def addPiece (D : Finset α) (p : ColoredPartition α ℕ) : ColoredPartition α ℕ where
  col x := if x ∈ D then 0 else p.col x + 1
  blk x := if x ∈ D then D else p.blk x

/-- Evaluating `addPiece` on colors. -/
@[simp, scoped grind =] theorem addPiece_col (D : Finset α) (p : ColoredPartition α ℕ) (x : α) :
    (addPiece D p).col x = if x ∈ D then 0 else p.col x + 1 := by rw [addPiece]

/-- Evaluating `addPiece` on blocks. -/
@[simp, scoped grind =] theorem addPiece_blk (D : Finset α) (p : ColoredPartition α ℕ) (x : α) :
    (addPiece D p).blk x = if x ∈ D then D else p.blk x := by rw [addPiece]

/-- Apply `addPiece D` to partition leaves while leaving Johnson leaves unchanged. -/
@[expose] def addPieceOut (D : Finset α) : Option (SplitJohnsonOut α) → Option (SplitJohnsonOut α)
  | some (Sum.inl p) => some (Sum.inl (addPiece D p))
  | some (Sum.inr J) => some (Sum.inr J)
  | none => none

/-- `addPieceOut` on a partition leaf. -/
@[simp, scoped grind =] theorem addPieceOut_inl (D : Finset α) (p : ColoredPartition α ℕ) :
    addPieceOut D (some (Sum.inl p)) = some (Sum.inl (addPiece D p)) := by rw [addPieceOut]

/-- `addPieceOut` leaves Johnson leaves unchanged. -/
@[simp, scoped grind =] theorem addPieceOut_inr (D : Finset α) (J : CellJohnson α) :
    addPieceOut D (some (Sum.inr J)) = some (Sum.inr J) := by rw [addPieceOut]

/-- `addPieceOut` preserves `none`. -/
@[simp, scoped grind =] theorem addPieceOut_none (D : Finset α) :
    addPieceOut D none = none := by rw [addPieceOut]

/-- Attach a dropped piece `D` to every leaf of a Split-or-Johnson tree. -/
@[expose] def withPiece (D : Finset α) (t : SplitJohnsonTree α) : SplitJohnsonTree α :=
  t.bind fun o => .leaf (addPieceOut D o)

/-- Adding a disjoint piece of size `≤ t` extends a colored `t`-partition of `W` to `D ∪ W`. -/
theorem isColoredPartition_addPiece {W D : Finset α} {t : ℕ} {p : ColoredPartition α ℕ}
    (hp : IsColoredPartition W t p) (hD : Disjoint D W) (hDt : D.card ≤ t) :
    IsColoredPartition (D ∪ W) t (addPiece D p) := by
  have hW {v} (hv : v ∈ D ∪ W) (hvD : v ∉ D) : v ∈ W := (mem_union.mp hv).resolve_left hvD
  have hnD {v} (hv : v ∈ W) : v ∉ D := fun h => disjoint_left.mp hD h hv
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw => ?_, fun v hv w hw => ?_,
    fun v hv w hw hvw => ?_, fun v hv h1 w hw hwv => ?_, fun v hv => ?_⟩
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte]
    exact hp.mem_blk v (hW hv hvD)
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte]
    · exact subset_union_left
    · exact (hp.blk_sub v (hW hv hvD)).trans subset_union_right
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte] at hw ⊢
    · exact ite_eq_left hw
    · rw [ite_eq_right (hnD (hp.blk_sub v (hW hv hvD) hw))]
      exact hp.blk_eq v (hW hv hvD) w hw
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, addPiece_col, hvD, ↓reduceIte] at hw ⊢
    · exact ite_eq_left hw
    · rw [ite_eq_right (hnD (hp.blk_sub v (hW hv hvD) hw)), hp.col_eq v (hW hv hvD) w hw]
  · by_cases hvD : v ∈ D <;> by_cases hwD : w ∈ D <;>
      simp only [addPiece_col, addPiece_blk, hvD, hwD, ↓reduceIte] at hvw ⊢
    · omega
    · omega
    · exact hp.card_eq v (hW hv hvD) w (hW hw hwD) (by omega)
  · by_cases hvD : v ∈ D <;> by_cases hwD : w ∈ D <;>
      simp only [addPiece_col, addPiece_blk, hvD, hwD, ↓reduceIte] at h1 hwv
    · exact card_le_one.mp h1.le w hwD v hvD
    · omega
    · omega
    · exact hp.admissible v (hW hv hvD) h1 w (hW hw hwD) (by omega)
  · by_cases hvD : v ∈ D <;> simp only [addPiece_blk, hvD, ↓reduceIte]
    · exact hDt
    · exact hp.card_le v (hW hv hvD)

/-- Adding the complement `V \ W` as a dropped piece. -/
theorem isColoredPartition_addPiece' {W V : Finset α} {t : ℕ} {p : ColoredPartition α ℕ}
    (hp : IsColoredPartition W t p) (hWV : W ⊆ V) (hD : (V \ W).card ≤ t) :
    IsColoredPartition V t (addPiece (V \ W) p) := by
  simpa only [sdiff_union_of_subset hWV] using isColoredPartition_addPiece hp sdiff_disjoint hD

/-- `addPieceOut` preserves `ValidOut`. -/
theorem validOut_addPieceOut {W D : Finset α} {t : ℕ} {o : Option (SplitJohnsonOut α)}
    (h : ValidOut W t o) (hD : Disjoint D W) (hDt : D.card ≤ t) :
    ValidOut (D ∪ W) t (addPieceOut D o) := by
  match o, h with
  | some (Sum.inl p), h => exact isColoredPartition_addPiece h hD hDt
  | some (Sum.inr J), h => exact h.mono subset_union_right

/-- `withPiece` preserves liveness and leaf validity on `D ∪ W`. -/
theorem withPiece_valid {W D : Finset α} {t : ℕ} {T : SplitJohnsonTree α}
    (hT : T.Live ∧ T.AllLeaves (ValidOut W t)) (hD : Disjoint D W) (hDt : D.card ≤ t) :
    (withPiece D T).Live ∧ (withPiece D T).AllLeaves (ValidOut (D ∪ W) t) :=
  ⟨ChoiceTree.live_bind hT.1 (hT.2.mono fun _ _ => trivial),
    ChoiceTree.allLeaves_bind (hT.2.mono fun _ ho => validOut_addPieceOut ho hD hDt)⟩

/-- `withPiece (V \ W)` lifts validity from `W ⊆ V` to `V`. -/
theorem withPiece_valid' {W V : Finset α} {t : ℕ} {T : SplitJohnsonTree α}
    (hT : T.Live ∧ T.AllLeaves (ValidOut W t)) (hWV : W ⊆ V) (hD : (V \ W).card ≤ t) :
    (withPiece (V \ W) T).Live ∧ (withPiece (V \ W) T).AllLeaves (ValidOut V t) := by
  simpa only [sdiff_union_of_subset hWV] using withPiece_valid hT sdiff_disjoint hD

/-- Attaching a dropped piece does not change the path count. -/
@[simp, scoped grind =] theorem count_withPiece (D : Finset α) (T : SplitJohnsonTree α) :
    (withPiece D T).count = T.count := by
  rw [withPiece]
  induction T with
  | leaf _ => rfl
  | node S k ih =>
    simp only [ChoiceTree.bind_node, ChoiceTree.count_node]
    exact sum_congr rfl fun c _ => ih c

/-- `addPiece` is equivariant under `Equiv.Perm`. -/
theorem addPiece_smul (σ : Equiv.Perm α) (D : Finset α) (p : ColoredPartition α ℕ) :
    σ • addPiece D p = addPiece (σ • D) (σ • p) := by
  refine ColoredPartition.ext (funext fun x => ?_) (funext fun x => ?_)
  · simp only [smul_coloredPartition_col, addPiece_col, inv_smul_mem_iff]
  · simp only [smul_coloredPartition_blk, addPiece_blk, inv_smul_mem_iff]
    split_ifs <;> rfl

/-- `addPieceOut` is equivariant under `Equiv.Perm`. -/
theorem addPieceOut_smul (σ : Equiv.Perm α) (D : Finset α) (o : Option (SplitJohnsonOut α)) :
    σ • addPieceOut D o = addPieceOut (σ • D) (σ • o) := by
  rcases o with _ | p | J
  · rfl
  · exact congrArg (some ∘ Sum.inl) (addPiece_smul σ D p)
  · rfl

/-- `withPiece` is equivariant under `ChoiceTree.act`. -/
theorem withPiece_act (σ : Equiv.Perm α) (D : Finset α) (T : SplitJohnsonTree α) :
    (withPiece D T).act σ = withPiece (σ • D) (T.act σ) :=
  (ChoiceTree.act_bind_of_eq σ T fun o => by
    simp only [ChoiceTree.act_leaf, addPieceOut_smul]).symm

end Pieces

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

private example :
    let t : SplitJohnsonTree (Fin 0) :=
      .leaf (some (.inl (ColoredPartition.ofColoring univ fun x => x.elim0)))
    t.Live ∧ t.count = 1 ∧ t.AllLeaves (ValidOut (univ : Finset (Fin 0)) 0) :=
  ⟨trivial, rfl, isColoredPartition_ofColoring fun v => v.elim0⟩

private example :
    let t : SplitJohnsonTree (Fin 1) :=
      .leaf (some (.inl (ColoredPartition.ofColoring univ fun _ => 0)))
    t.Live ∧ t.count = 1 ∧ t.AllLeaves (ValidOut (univ : Finset (Fin 1)) 1) :=
  ⟨trivial, rfl, isColoredPartition_ofColoring fun _ _ => (card_filter_le _ _).trans (by simp)⟩

private example :
    let V : Finset (JohnsonVertex 5 2 ⊕ Fin 5) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Λ : Finset (Finset (JohnsonVertex 5 2 ⊕ Fin 5)) :=
      (univ : Finset (Fin 5)).image fun i => {Sum.inr i}
    let J : CellJohnson (JohnsonVertex 5 2 ⊕ Fin 5) :=
      ⟨V, Λ, 2, fun q => match q with
        | .inl v => v.val.image fun i => {Sum.inr i}
        | .inr _ => ∅⟩
    IsCellJohnson V 5 J ∧ IsCellJohnson V 5 J.trim ∧
      Nonempty (JohnsonEmbedding J.carrier (fun u v => (J.embed u \ J.embed v).card)
        J.cells.card J.subsetSize) := by
  intro V Λ J
  have hinj : Function.Injective (fun i : Fin 5 =>
      ({Sum.inr i} : Finset (JohnsonVertex 5 2 ⊕ Fin 5))) :=
    fun _ _ h => Sum.inr_injective (singleton_injective h)
  have hcardV : V.card = 10 := by
    rw [card_map, card_univ]
    simp only [JohnsonVertex, Fintype.card_finset_len, Fintype.card_fin]
    rfl
  have hcardΛ : Λ.card = 5 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hJ : IsCellJohnson V 5 J := by
    refine ⟨Subset.rfl, by dsimp only [J]; omega, le_rfl, by dsimp only [J]; omega,
     fun _ ha => let ⟨_, _, hi⟩ := mem_image.mp ha; hi ▸ singleton_nonempty _,
     fun _ ha _ hb hne => let ⟨_, _, hi⟩ := mem_image.mp ha; let ⟨_, _, hj⟩ := mem_image.mp hb
       hi ▸ hj ▸ disjoint_singleton.mpr fun h => hne (by rw [← hi, ← hj, h]),
     fun _ hq => ?_, fun _ hq _ hq' heq => ?_, fun T hT => ?_⟩
    · obtain ⟨v, _, rfl⟩ := mem_map.mp hq
      dsimp only [J, Function.Embedding.coeFn_mk]
      exact mem_powersetCard.mpr ⟨image_subset_image (subset_univ _),
        by rw [card_image_of_injective _ hinj, v.property]⟩
    · obtain ⟨v, _, rfl⟩ := mem_map.mp hq
      obtain ⟨w, _, rfl⟩ := mem_map.mp hq'
      refine congrArg Sum.inl (Subtype.ext (Finset.ext fun i => ?_))
      have hm := congrArg (({Sum.inr i} : Finset (JohnsonVertex 5 2 ⊕ Fin 5)) ∈ ·) heq
      dsimp only [J, Function.Embedding.coeFn_mk] at hm
      exact iff_of_eq (by simpa only [mem_image, hinj.eq_iff, exists_eq_right] using hm)
    · obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
      let S : Finset (Fin 5) := univ.filter fun i => ({Sum.inr i} : Finset _) ∈ T
      have hTimg : S.image (fun i => ({Sum.inr i} : Finset (JohnsonVertex 5 2 ⊕ Fin 5))) = T :=
        Finset.ext fun a => by
          simp only [S, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, hi, ha⟩ => ha ▸ hi, fun ha =>
            let ⟨i, _, hi⟩ := mem_image.mp (hTsub ha); ⟨i, hi ▸ ha, hi⟩⟩
      exact ⟨.inl ⟨S, by rw [← card_image_of_injective S hinj, hTimg, hTcard]⟩,
        mem_map_of_mem _ (mem_univ _), hTimg⟩
  exact ⟨hJ, hJ.trim, hJ.toJohnsonEmbedding⟩

end Witnesses

end Cslib.Combinatorics.SplitOrJohnson
