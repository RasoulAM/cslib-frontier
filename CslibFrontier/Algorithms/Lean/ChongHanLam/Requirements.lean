/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multigraph.LightestLeavingEdge
import CslibFrontier.Foundations.Data.Finset.Lowest
import CslibFrontier.Foundations.Data.Set.Card

/-!
# Chong–Han–Lam threads: the requirements on the lists

[ChongHanLam2001] compute the Borůvka stages of a graph by concurrent threads. A thread
keeps, for some trees of the forest built so far, a list of edges leaving the tree and
a threshold. Their §4 states five requirements, R1 to R5, that the lists satisfy after
every phase. This file states the requirements for a forest `B`, a size bound `N` (the
paper's `2 ^ i`) and a length bound `c`. It proves that lists of length at most one that
satisfy them yield a Borůvka stage, that lists of length `c` have room for the edges R3
asks for (Lemma 4.1), and that the lists before the first phase satisfy them.

A list entry is a pair `(e, x)` of an edge and the end it is stored at. Lists are not
objects here. A state records which vertices are grouped into one list, and the list of
a vertex consists of the entries stored in its group.

The paper calls an edge of a tree light when few vertices are reachable from the tree
through lighter edges. Only the weight of the edge matters, so `Light` is a predicate on
weights, and R4 asks for a threshold that is not light instead of the weight of a heavy
edge of the tree. The paper's R4 implies this one. Trees and bases are counted in `ℕ∞`,
so that an infinite one is not small.

The paper's R1 asks that every tree with fewer than `2 ^ i` vertices is represented by a
list, and its R3 speaks of the tree that a list represents. Here R3 is stated for every
tree: a light primary edge leaving a tree is stored at its end in the tree. A tree with
fewer than `N` vertices that an edge leaves is then represented, since its lightest
leaving edge is light and primary (`Requirements.represented`). A tree that no edge leaves
is a whole component of the graph. It needs no list, and the paper's step 2(c) (§5.4)
removes its empty list. So the requirements also cover graphs that are not connected.

R5 is the stronger form that the paper states after it: the threshold is also at most the
weight of a missing edge that is not primary while its other entry is still stored.

## Main definitions

* `Cslib.Algorithms.ChongHanLam.base`: the vertices reachable from a tree through
  lighter edges.
* `Cslib.Algorithms.ChongHanLam.Light`: a weight whose base has fewer than `N` vertices.
* `Cslib.Algorithms.ChongHanLam.IsPrimary`: the lightest edge between two trees.
* `Cslib.Algorithms.ChongHanLam.IsCore`: the end, in a small tree, of the lightest edge
  leaving it.
* `Cslib.Algorithms.ChongHanLam.State`: the lists and thresholds of a thread.
* `Cslib.Algorithms.ChongHanLam.Requirements`: R1 to R5.
* `Cslib.Algorithms.ChongHanLam.output`: the edges a thread reports.
* `Cslib.Algorithms.ChongHanLam.lightPrimary`: the light primary edges leaving a tree.
* `Cslib.Algorithms.ChongHanLam.initial`: the lists before the first phase.

## Main results

* `Cslib.Algorithms.ChongHanLam.Requirements.represented`: a tree with fewer than `N`
  vertices that an edge leaves is represented.
* `Cslib.Algorithms.ChongHanLam.Requirements.hooks`: with lists of length at most one,
  every reported edge is the lightest edge leaving its tree.
* `Cslib.Algorithms.ChongHanLam.Requirements.covers`: every tree with fewer than `N`
  vertices that an edge leaves has its lightest leaving edge reported.
* `Cslib.Algorithms.ChongHanLam.Requirements.isStaged_succ`: so lists of length at most
  one for the first `n` stages, with `N = 2 ^ (n + 1)`, report stage `n + 1`.
* `Cslib.Multigraph.IsStaged.encard_lightPrimary_le`: for distinct weights, a tree of the
  first `a` stages has at most `2 ^ (i - a) - 1` primary leaving edges that are light for
  the size bound `2 ^ i` ([ChongHanLam2001], Lemma 4.1).
* `Cslib.Algorithms.ChongHanLam.encard_lightPrimary_le`: its general form, for trees of
  at least `g` vertices and `N ≤ (c + 1) * g`.
* `Cslib.Algorithms.ChongHanLam.requirements_initial`: for distinct weights, the initial
  lists satisfy the requirements on a graph without loops and parallel edges.

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §4.
-/

public section

namespace Cslib.Algorithms.ChongHanLam

open Cslib.Multigraph

variable {V E W : Type*} [LinearOrder W] {ends : E → Sym2 V} {w : E → W} {S : Finset E}
  {N : ℕ}

/-- The vertices reachable from `v` through the forest `B` and edges of `S` lighter than
`α`: the union of the trees in the paper's `base`. -/
@[expose] def base (ends : E → Sym2 V) (w : E → W) (S : Finset E) (B : Set E) (v : V)
    (α : W) : Set V :=
  joined ends (B ∪ {f | f ∈ S ∧ w f < α}) v

/-- The base grows with the forest and with the weight. -/
theorem base_mono {B C : Set E} (h : B ⊆ C) {α β : W} (hαβ : α ≤ β) (v : V) :
    base ends w S B v α ⊆ base ends w S C v β :=
  joined_mono (Set.union_subset_union h (by
    rintro f ⟨hf, hlt⟩
    exact ⟨hf, hlt.trans_le hαβ⟩)) v

/-- The base depends only on the tree. -/
theorem base_congr {B : Set E} {u v : V} (h : Joins ends B u v) (α : W) :
    base ends w S B u α = base ends w S B v α :=
  joined_eq_of_joins (h.mono Set.subset_union_left)

/-- The weight `α` is light for the tree of `v`: its base has fewer than `N` vertices.
A weight that is not light is heavy. -/
@[expose] def Light (ends : E → Sym2 V) (w : E → W) (S : Finset E) (N : ℕ) (B : Set E)
    (v : V) (α : W) : Prop :=
  (base ends w S B v α).encard < N

/-- A light weight stays light for a smaller forest and a smaller weight. So a light
weight of a tree is below every heavy one, and heavy weights stay heavy as trees merge. -/
theorem Light.mono {B C : Set E} {α β : W} {v : V}
    (h : Light ends w S N C v β) (hBC : B ⊆ C) (hαβ : α ≤ β) : Light ends w S N B v α :=
  (Set.encard_le_encard (base_mono hBC hαβ v)).trans_lt h

/-- A weight is light or heavy for a tree, whichever vertex of the tree it is asked at. -/
theorem Light.congr {B : Set E} {u v : V} {α : W} (h : Light ends w S N B u α)
    (huv : Joins ends B u v) : Light ends w S N B v α := by
  rwa [Light, ← base_congr huv]

/-- `e` is primary: no edge of `S` between the two trees of `B` that `e` joins is
lighter. -/
@[expose] def IsPrimary (ends : E → Sym2 V) (w : E → W) (S : Finset E) (B : Set E)
    (e : E) : Prop :=
  ∀ f ∈ S, ∀ x y a b, ends e = s(x, y) → ends f = s(a, b) → Joins ends B x a →
    Joins ends B y b → w e ≤ w f

/-- A primary edge is primary for a smaller forest. -/
theorem IsPrimary.mono {B C : Set E} {e : E} (h : IsPrimary ends w S C e) (hBC : B ⊆ C) :
    IsPrimary ends w S B e :=
  fun f hf x y a b hxy hab hxa hyb => h f hf x y a b hxy hab (hxa.mono hBC) (hyb.mono hBC)

/-- The lightest edge leaving a tree is primary. -/
theorem _root_.Cslib.Multigraph.IsLightestLeaving.isPrimary {B : Set E} {v : V} {e : E}
    (h : IsLightestLeaving ends w S (joined ends B v) e) : IsPrimary ends w S B e := by
  intro f hf x y a b hxy hab hxa hyb
  refine h.le f hf ?_
  obtain ⟨x', y', hxy', hx', hy'⟩ := Graph.mem_edgeCut_iff.1 h.mem_edgeCut
  rcases Sym2.eq_iff.1 (hxy.symm.trans hxy') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Graph.mem_edgeCut_iff.2
      ⟨a, b, hab, Joins.trans hx' hxa, fun hb => hy' (Joins.trans hb hyb.symm)⟩
  · exact Graph.mem_edgeCut_iff.2
      ⟨b, a, hab.trans Sym2.eq_swap, Joins.trans hx' hyb,
        fun ha => hy' (Joins.trans ha hxa.symm)⟩

/-- The base of the lightest edge leaving a tree of a larger forest, at a vertex of the
tree, lies in the tree. -/
theorem _root_.Cslib.Multigraph.IsLightestLeaving.base_subset {B C : Set E} {v p : V}
    {l : E} (hl : IsLightestLeaving ends w S (joined ends C v) l) (hBC : B ⊆ C)
    (hp : p ∈ joined ends C v) : base ends w S B p (w l) ⊆ joined ends C v := by
  intro z hz
  by_contra hzn
  obtain ⟨k, hk, hkcut⟩ := Joins.exists_mem_edgeCut hz hp hzn
  rcases hk with hk | ⟨hkS, hklt⟩
  · exact notMem_edgeCut_joined (hBC hk) v hkcut
  · exact (hl.le k hkS hkcut).not_gt hklt

/-- For distinct weights, an edge of the minimum spanning forest outside a forest `B`
inside it is primary for `B` ([ChongHanLam2001], §4, pp. 305–306). -/
theorem isPrimary_of_mem_msf (hw : Function.Injective w) {B : Set E}
    (hB : B ⊆ msf ends w S) {e : E} (he : e ∈ msf ends w S) (heB : e ∉ B) :
    IsPrimary ends w S B e := by
  intro f hf x y a b hxy hab hxa hyb
  by_contra hlt
  rw [not_le] at hlt
  have hlight : {g | g ∈ msf ends w S ∧ w g ≤ w f} ⊆ (msf ends w S : Set E) \ {e} :=
    fun g hg => ⟨hg.1, fun h => (hg.2.trans_lt hlt).ne (congrArg w h)⟩
  have hab' := (joins_msf_of_mem (w := w) hf hab).mono hlight
  have hsub : B ⊆ (msf ends w S : Set E) \ {e} := fun g hg => ⟨hB hg, fun h => heB (h ▸ hg)⟩
  exact isAcyclic_iff.1 (isAcyclic_msf w hw) e he x y hxy
    (((hxa.mono hsub).trans hab').trans (hyb.mono hsub).symm)

/-- Two trees with an edge of `S` between them have a primary edge between them, which is
the lightest such edge. -/
theorem exists_isPrimary_le {B : Set E} {e : E} {x y : V} (he : e ∈ S)
    (hxy : ends e = s(x, y)) :
    ∃ e₀ x₀ y₀, e₀ ∈ S ∧ ends e₀ = s(x₀, y₀) ∧ Joins ends B x x₀ ∧ Joins ends B y y₀ ∧
      IsPrimary ends w S B e₀ ∧ w e₀ ≤ w e := by
  classical
  set K : Finset E := S.filter fun k =>
    ∃ p q, ends k = s(p, q) ∧ Joins ends B x p ∧ Joins ends B y q
  have heK : e ∈ K := Finset.mem_filter.2 ⟨he, x, y, hxy, Joins.refl _, Joins.refl _⟩
  obtain ⟨e₀, he₀K, hmin⟩ := K.exists_min_image w ⟨e, heK⟩
  obtain ⟨he₀S, x₀, y₀, hxy₀, hxx₀, hyy₀⟩ := Finset.mem_filter.1 he₀K
  refine ⟨e₀, x₀, y₀, he₀S, hxy₀, hxx₀, hyy₀,
    fun k hk p q p' q' hpq hpq' hpp' hqq' => hmin k (Finset.mem_filter.2 ⟨hk, ?_⟩), hmin e heK⟩
  rcases Sym2.eq_iff.1 (hxy₀.symm.trans hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p', q', hpq', hxx₀.trans hpp', hyy₀.trans hqq'⟩
  · exact ⟨q', p', hpq'.trans Sym2.eq_swap, hxx₀.trans hqq', hyy₀.trans hpp'⟩

/-- `a` is the core of a small tree: the end, in a tree of `B` with fewer than `N`
vertices, of the lightest edge `f` leaving the tree. -/
structure IsCore (ends : E → Sym2 V) (w : E → W) (S : Finset E) (N : ℕ) (B : Set E) (a : V)
    (f : E) : Prop where
  /-- The tree has fewer than `N` vertices. -/
  small : (joined ends B a).encard < N
  /-- `f` is the lightest edge leaving the tree. -/
  lightest : IsLightestLeaving ends w S (joined ends B a) f
  /-- `a` is an end of `f`. -/
  mem : a ∈ ends f

/-- A tree with fewer than `N` vertices that an edge leaves has a core. -/
theorem exists_isCore {B : Set E} {v : V} (hv : (joined ends B v).encard < N)
    (hex : ∃ e ∈ S, e ∈ (toGraph ends).edgeCut (joined ends B v)) :
    ∃ a f, Joins ends B v a ∧ IsCore ends w S N B a f := by
  obtain ⟨e, he, hcut⟩ := hex
  obtain ⟨f, hf⟩ := exists_isLightestLeaving (w := w) he hcut
  obtain ⟨a, b, hab, ha, -⟩ := exists_ends_of_mem_edgeCut_joined hf.mem_edgeCut
  have heq := joined_eq_of_joins (ends := ends) (B := B) ha
  exact ⟨a, f, ha, heq ▸ hv, heq ▸ hf, hab ▸ Sym2.mem_mk_left a b⟩

/-- A tree that an edge of light weight leaves has a core. -/
theorem Light.exists_isCore {B : Set E} {x y : V} {e : E} (hl : Light ends w S N B x (w e))
    (he : e ∈ S) (hxy : ends e = s(x, y)) (hy : ¬Joins ends B x y) :
    ∃ a f, Joins ends B x a ∧ IsCore ends w S N B a f :=
  Cslib.Algorithms.ChongHanLam.exists_isCore
    ((Set.encard_le_encard (joined_mono Set.subset_union_left x)).trans_lt hl)
    ⟨e, he, mem_edgeCut_joined hxy hy⟩

namespace IsCore

variable {B : Set E} {a : V} {f : E}

/-- The far end of the lightest leaving edge is outside the tree. -/
theorem exists_ends (h : IsCore ends w S N B a f) : ∃ b, ends f = s(a, b) ∧ ¬Joins ends B a b := by
  obtain ⟨p, q, (hpq : ends f = s(p, q)), -, hq⟩ := Graph.mem_edgeCut_iff.1 h.lightest.mem_edgeCut
  have ha := h.mem
  rw [hpq, Sym2.mem_iff] at ha
  rcases ha with rfl | rfl
  · exact ⟨q, hpq, hq⟩
  · exact absurd (mem_joined_self B a) hq

/-- The weight of the lightest leaving edge of a small tree is light. -/
theorem light (h : IsCore ends w S N B a f) : Light ends w S N B a (w f) :=
  (Set.encard_le_encard (h.lightest.base_subset subset_rfl (mem_joined_self B a))).trans_lt
    h.small

/-- For distinct weights, a part of a small tree contains the core when an edge leaving
the part is the lightest edge leaving the tree. -/
theorem mem_of_isLightestLeaving (h : IsCore ends w S N B a f) (hw : Function.Injective w)
    {P : Set V} (hP : P ⊆ joined ends B a) {l : E} (hl : l ∈ (toGraph ends).edgeCut P)
    (hlT : IsLightestLeaving ends w S (joined ends B a) l) : a ∈ P := by
  obtain ⟨a', b', hab', ha', hb'⟩ := exists_ends_of_mem_edgeCut_of_subset hP hl hlT.mem_edgeCut
  obtain ⟨b, hab, -⟩ := h.exists_ends
  rw [hlT.unique hw h.lightest] at hab'
  rcases Sym2.eq_iff.1 (hab'.symm.trans hab) with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact ha'
  · exact absurd (mem_joined_self _ _) hb'

end IsCore

/-- The lists of a thread. A list belongs to the vertices that `group` joins. `group` is
kept beside the forest because it can join less: a phase merges lists only along the new
forest edges that are stored at both ends. -/
structure State (V E W : Type*) where
  /-- The entries of all lists: an edge with the end it is stored at. -/
  darts : Finset (E × V)
  /-- Vertices joined by these edges share a list. -/
  group : Set E
  /-- The vertices whose group has a list. -/
  live : Set V
  /-- The threshold of the list of a vertex. -/
  threshold : V → WithTop W

/-- The edges a thread reports: the list entries below the threshold of their list. -/
@[expose] def output (w : E → W) (σ : State V E W) : Set E :=
  {e | ∃ x, (e, x) ∈ σ.darts ∧ (w e : WithTop W) < σ.threshold x}

/-- The requirements R1 to R5 of [ChongHanLam2001], §4, on the lists `σ` of a thread
for the forest `B`, with lists of length at most `c`. A tree of `B` is represented when
one of its vertices is live; that a small tree is represented is
`Requirements.represented`. `live` and `threshold` are given at every vertex and are not
required to be constant on a list: R4 and R5 hold at every live vertex of a tree. -/
structure Requirements (ends : E → Sym2 V) (w : E → W) (S : Finset E) (N : ℕ) (B : Set E)
    (c : ℕ) (σ : State V E W) : Prop where
  /-- A list lies inside one tree. -/
  group_subset : σ.group ⊆ B
  /-- R1: an entry is an edge of `S` stored at a live end, and it leaves the tree of that
  end. -/
  external {e : E} {x : V} : (e, x) ∈ σ.darts →
    e ∈ S ∧ x ∈ σ.live ∧ ∃ y, ends e = s(x, y) ∧ ¬Joins ends B x y
  /-- R1: a tree has at most one list. -/
  unique {u v : V} : u ∈ σ.live → v ∈ σ.live → Joins ends B u v → Joins ends σ.group u v
  /-- R2: a list has at most `c` entries. -/
  card_le (u : V) : {d | d ∈ σ.darts ∧ Joins ends σ.group u d.2}.ncard ≤ c
  /-- R3: a light primary edge leaving a tree is stored at its end in the tree. -/
  mem_of_light {x y : V} {e : E} : e ∈ S → ends e = s(x, y) → ¬Joins ends B x y →
    IsPrimary ends w S B e → Light ends w S N B x (w e) → (e, x) ∈ σ.darts
  /-- R3: a stored edge that is not primary is heavy. -/
  heavy_of_not_isPrimary {e : E} {x : V} : (e, x) ∈ σ.darts → ¬IsPrimary ends w S B e →
    ¬Light ends w S N B x (w e)
  /-- R4: a finite threshold is heavy. -/
  threshold_heavy {u : V} {α : W} : u ∈ σ.live → σ.threshold u = α →
    ¬Light ends w S N B u α
  /-- R5: the threshold is at most the weight of a leaving edge missing from the list
  that is primary or whose other entry is still stored. -/
  threshold_le {u x y : V} {e : E} : u ∈ σ.live → Joins ends B u x → e ∈ S →
    ends e = s(x, y) → ¬Joins ends B x y → (e, x) ∉ σ.darts →
    IsPrimary ends w S B e ∨ (e, y) ∈ σ.darts → σ.threshold u ≤ w e

namespace Requirements

variable {B : Set E} {c : ℕ} {σ : State V E W}

/-- R3 for a larger forest: an edge that is light and primary for a forest containing `B`
is stored, since it is light and primary for `B`. -/
theorem mem_of_light_of_subset (h : Requirements ends w S N B c σ) {C : Set E} (hBC : B ⊆ C)
    {x y : V} {e : E} (he : e ∈ S) (hxy : ends e = s(x, y)) (hy : ¬Joins ends C x y)
    (hprim : IsPrimary ends w S C e) (hl : Light ends w S N C x (w e)) : (e, x) ∈ σ.darts :=
  h.mem_of_light he hxy (fun hj => hy (hj.mono hBC)) (hprim.mono hBC) (hl.mono hBC le_rfl)

/-- The lightest edge leaving a small tree of a forest containing `B` is stored at its end
in the tree: it is light and primary. -/
theorem mem_darts_of_isCore (h : Requirements ends w S N B c σ) {C : Set E} (hBC : B ⊆ C)
    {a : V} {f : E} (hc : IsCore ends w S N C a f) : (f, a) ∈ σ.darts := by
  obtain ⟨b, hab, hb⟩ := hc.exists_ends
  exact h.mem_of_light_of_subset hBC hc.lightest.mem hab hb hc.lightest.isPrimary hc.light

/-- R4 as it is used: a weight that is light at a live vertex is below its threshold. -/
theorem lt_threshold_of_light (h : Requirements ends w S N B c σ) {u : V} {α : W}
    (hu : u ∈ σ.live) (hl : Light ends w S N B u α) : (α : WithTop W) < σ.threshold u := by
  cases hth : σ.threshold u with
  | top => exact WithTop.coe_lt_top _
  | coe β =>
    exact WithTop.coe_lt_coe.2 (lt_of_not_ge fun hle =>
      h.threshold_heavy hu hth (hl.mono subset_rfl hle))

/-- R1: a tree with fewer than `N` vertices that an edge leaves is represented. -/
theorem represented (h : Requirements ends w S N B c σ) {v : V}
    (hv : (joined ends B v).encard < N)
    (hex : ∃ e ∈ S, e ∈ (toGraph ends).edgeCut (joined ends B v)) :
    ∃ u ∈ σ.live, Joins ends B v u := by
  obtain ⟨a, f, hva, hc⟩ := exists_isCore (w := w) hv hex
  exact ⟨a, (h.external (h.mem_darts_of_isCore subset_rfl hc)).2.1, hva⟩

/-- With lists of length at most one, every reported edge is the lightest edge leaving
its tree. -/
theorem hooks (h : Requirements ends w S N B 1 σ) : Hooks ends w S B (output w σ) := by
  rintro e ⟨x, hd, hlt⟩
  obtain ⟨heS, hx, y, hxy, hy⟩ := h.external hd
  have hcut := mem_edgeCut_joined hxy hy
  obtain ⟨f, hf⟩ := exists_isLightestLeaving (w := w) heS hcut
  refine ⟨x, heS, hcut, fun g hg hgcut => (hf.le e heS hcut).lt_or_eq.elim
    (fun hfe => absurd hlt ?_) fun hfe => hfe ▸ hf.le g hg hgcut⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exists_ends_of_mem_edgeCut_joined hf.mem_edgeCut
  by_cases hmem : (f, a) ∈ σ.darts
  · have hxa : Joins ends σ.group x a := h.unique hx (h.external hmem).2.1 ha
    have hsub : ({(e, x), (f, a)} : Set (E × V)) ⊆
        {d | d ∈ σ.darts ∧ Joins ends σ.group x d.2} := by
      rintro d (rfl | rfl)
      · exact ⟨hd, Joins.refl _⟩
      · exact ⟨hmem, hxa⟩
    have hne : (e, x) ≠ (f, a) := fun heq => hfe.ne' (congrArg (fun d => w d.1) heq)
    have hcard := (Set.ncard_le_ncard hsub
      (σ.darts.finite_toSet.subset fun d hd => hd.1)).trans (h.card_le x)
    rw [Set.ncard_pair hne] at hcard
    exact absurd hcard (by decide)
  · exact not_lt.2 ((h.threshold_le hx ha hf.mem hab hb hmem (.inl hf.isPrimary)).trans
      (WithTop.coe_le_coe.2 hfe.le))

/-- Every tree with fewer than `N` vertices that an edge leaves has its lightest leaving
edge reported. -/
theorem covers (h : Requirements ends w S N B c σ) {v : V}
    (hv : (joined ends B v).encard < N)
    (hex : ∃ e ∈ S, e ∈ (toGraph ends).edgeCut (joined ends B v)) :
    ∃ g ∈ output w σ, IsLightestLeaving ends w S (joined ends B v) g := by
  obtain ⟨a, f, hva, hc⟩ := exists_isCore (w := w) hv hex
  have hmem := h.mem_darts_of_isCore subset_rfl hc
  exact ⟨f, ⟨a, hmem, h.lt_threshold_of_light (h.external hmem).2.1 hc.light⟩,
    joined_eq_of_joins hva ▸ hc.lightest⟩

/-- Lists of length at most one that meet the requirements for the first `n` stages, with
size bound `2 ^ (n + 1)`, report stage `n + 1`: the summary of [ChongHanLam2001], §4
(p. 307). -/
theorem isStaged_succ {B : ℕ → Set E} {n : ℕ}
    (h : Requirements ends w S (2 ^ (n + 1)) (upTo B n) 1 σ) (hB : IsStaged ends w S B n)
    (hout : B (n + 1) = output w σ) : IsStaged ends w S B (n + 1) :=
  hB.succ (hout ▸ h.hooks) fun _ hv hex => hout ▸ h.covers hv hex

end Requirements

/-! ### Lemma 4.1 -/

section LightPrimary

open Finset

/-- The light primary edges leaving the tree of `v`, each with its end in the tree. -/
@[expose] def lightPrimary (ends : E → Sym2 V) (w : E → W) (S : Finset E) (N : ℕ)
    (B : Set E) (v : V) : Set (E × V) :=
  {d | d.1 ∈ S ∧ Joins ends B v d.2 ∧ (∃ y, ends d.1 = s(d.2, y) ∧ ¬Joins ends B d.2 y) ∧
    IsPrimary ends w S B d.1 ∧ Light ends w S N B d.2 (w d.1)}

/-- For distinct weights, a tree has at most `c` light primary leaving edges, when every
tree that an edge leaves has at least `g` vertices and `N ≤ (c + 1) * g`: the general
form of [ChongHanLam2001], Lemma 4.1. The base of the heaviest of them contains the tree
and the trees at the far ends of the others. -/
theorem encard_lightPrimary_le (hw : Function.Injective w) {B : Set E} {g c : ℕ}
    (hB : Grown ends S B g) (hN : N ≤ (c + 1) * g) (v : V) :
    (lightPrimary ends w S N B v).encard ≤ c := by
  classical
  have : Nonempty V := ⟨v⟩
  set X := lightPrimary ends w S N B v
  refine Set.encard_le_coe_iff_forall_finset.2 fun F hF => ?_
  replace hF : ∀ d ∈ F, d ∈ X := fun d hd => hF (mem_coe.2 hd)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨m, hm, hmax⟩ := F.exists_max_image (fun d => w d.1)
    (card_pos.1 (Nat.zero_lt_of_lt hc))
  choose! head hhead using fun d (hd : d ∈ X) => hd.2.2.1
  have heq : ∀ d ∈ X, ∀ d' ∈ X, w d.1 = w d'.1 → d = d' := by
    rintro ⟨e, x⟩ hd ⟨e', x'⟩ hd' hww
    obtain rfl : e = e' := hw hww
    rcases Sym2.eq_iff.1 ((hhead _ hd).1.symm.trans (hhead _ hd').1) with ⟨rfl, -⟩ | ⟨hx, -⟩
    · rfl
    · exact absurd (hx ▸ hd'.2.1.symm.trans hd.2.1) (hhead _ hd').2
  set root : E × V → V := fun d => if d = m then v else head d with hroot
  have hsep : ∀ d ∈ X, ∀ d' ∈ X, d ≠ d' → ¬Joins ends B (root d) (root d') := by
    intro d hd d' hd' hne hj
    simp only [hroot] at hj
    split_ifs at hj with h h' h'
    · exact hne (h.trans h'.symm)
    · exact (hhead _ hd').2 (hd'.2.1.symm.trans hj)
    · exact (hhead _ hd).2 (hd.2.1.symm.trans hj.symm)
    · refine hne (heq d hd d' hd' (le_antisymm ?_ ?_))
      · exact hd.2.2.2.1 d'.1 hd'.1 _ _ _ _ (hhead _ hd).1 (hhead _ hd').1
          (hd.2.1.symm.trans hd'.2.1) hj
      · exact hd'.2.2.2.1 d.1 hd.1 _ _ _ _ (hhead _ hd').1 (hhead _ hd).1
          (hd'.2.1.symm.trans hd.2.1) hj.symm
  have hsize : ∀ d ∈ X, (g : ℕ∞) ≤ (joined ends B (root d)).encard := by
    intro d hd
    refine hB.le_encard hd.1 ?_
    simp only [hroot]
    split_ifs with h
    · exact Graph.mem_edgeCut_iff.2 ⟨d.2, head d, (hhead _ hd).1, hd.2.1,
        fun hj => (hhead _ hd).2 (hd.2.1.symm.trans hj)⟩
    · exact mem_edgeCut_joined ((hhead _ hd).1.trans Sym2.eq_swap)
        fun hj => (hhead _ hd).2 hj.symm
  have hsub : ∀ d ∈ F, joined ends B (root d) ⊆ base ends w S B v (w m.1) := by
    intro d hd z hz
    simp only [hroot] at hz
    split_ifs at hz with h
    · exact Joins.mono Set.subset_union_left hz
    · have hlt : w d.1 < w m.1 :=
        lt_of_le_of_ne (hmax d hd) fun hww => h (heq d (hF d hd) m (hF m hm) hww)
      exact ((Joins.mono Set.subset_union_left (hF d hd).2.1).trans
        (Joins.of_mem (Or.inr (show d.1 ∈ {f | f ∈ S ∧ w f < w m.1} from ⟨(hF d hd).1, hlt⟩))
          (hhead _ (hF d hd)).1)).trans
        (Joins.mono Set.subset_union_left hz)
  have hlight : (base ends w S B v (w m.1)).encard < N := by
    rw [base_congr (hF m hm).2.1]
    exact (hF m hm).2.2.2.2
  have hlt : #F * g < N := Nat.cast_lt.1 ((card_mul_le_encard_of_not_joins F root
    (fun d hd d' hd' => hsep d (hF d hd) d' (hF d' hd'))
    (fun d hd => hsize d (hF d hd)) hsub).trans_lt hlight)
  have := Nat.mul_le_mul_right g (show c + 1 ≤ #F from hc)
  omega

/-- The size bound `2 ^ i` fits the length bound `2 ^ (i - a) - 1` and trees of `2 ^ a`
vertices. -/
theorem two_pow_le_succ_mul_two_pow (i a : ℕ) : 2 ^ i ≤ (2 ^ (i - a) - 1 + 1) * 2 ^ a := by
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_add]
  exact Nat.pow_le_pow_right two_pos le_tsub_add

/-- **Lemma 4.1 of [ChongHanLam2001]** (p. 306). For distinct weights, a tree of the first
`a` stages has at most `2 ^ (i - a) - 1` primary leaving edges that are light for the size
bound `2 ^ i`. The paper has `a = a_j = i - ⌊i / 2 ^ j⌋`. For `i < a` the bound is `0`: no
edge leaving such a tree is light. -/
theorem _root_.Cslib.Multigraph.IsStaged.encard_lightPrimary_le {B : ℕ → Set E} {a : ℕ}
    (h : IsStaged ends w S B a) (hw : Function.Injective w) (i : ℕ) (v : V) :
    (lightPrimary ends w S (2 ^ i) (upTo B a) v).encard ≤ (2 ^ (i - a) - 1 : ℕ) :=
  Cslib.Algorithms.ChongHanLam.encard_lightPrimary_le hw h.grown
    (two_pow_le_succ_mul_two_pow i a) v

end LightPrimary

/-! ### Phase 0 -/

section Initial

open Finset

open scoped Classical in
/-- The edges of `S` at `x` lighter than `e`. -/
noncomputable def lighterAt (ends : E → Sym2 V) (w : E → W) (S : Finset E) (x : V) (e : E) :
    Finset E :=
  {f ∈ S | x ∈ ends f ∧ w f < w e}

theorem mem_lighterAt {x : V} {e f : E} :
    f ∈ lighterAt ends w S x e ↔ f ∈ S ∧ x ∈ ends f ∧ w f < w e := by
  simp [lighterAt]

-- Without loops and parallel edges, the lighter edges at `x` lead to distinct vertices
-- of the base other than `x`.
private theorem card_lighterAt_add_one_le_encard_base (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) (x : V) (e : E) :
    ((#(lighterAt ends w S x e) + 1 : ℕ) : ℕ∞) ≤ (base ends w S ∅ x (w e)).encard := by
  classical
  set Nb : Set V := {y | ∃ f ∈ S, w f < w e ∧ ends f = s(x, y)}
  have hx : x ∉ Nb := by
    rintro ⟨f, hf, -, hxx⟩
    exact hloop f hf (hxx ▸ Sym2.mk_isDiag_iff.2 rfl)
  have hsub : insert x Nb ⊆ base ends w S ∅ x (w e) := by
    rintro y (rfl | ⟨f, hf, hlt, hxy⟩)
    · exact Joins.refl _
    · exact Joins.of_mem (.inr ⟨hf, hlt⟩) hxy
  have himg : ends '' (lighterAt ends w S x e : Set E) ⊆ (fun y => s(x, y)) '' Nb := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hfS, hxf, hlt⟩ := mem_lighterAt.1 (mem_coe.1 hf)
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hxf
    exact ⟨y, ⟨f, hfS, hlt, hy⟩, hy.symm⟩
  have hinj : Set.InjOn ends (lighterAt ends w S x e : Set E) :=
    hpar.mono fun f hf => (mem_lighterAt.1 (mem_coe.1 hf)).1
  calc ((#(lighterAt ends w S x e) + 1 : ℕ) : ℕ∞)
      = (ends '' (lighterAt ends w S x e : Set E)).encard + 1 := by
        rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Nat.cast_add, Nat.cast_one]
    _ ≤ Nb.encard + 1 :=
        add_le_add_left ((Set.encard_le_encard himg).trans (Set.encard_image_le _ _)) 1
    _ = (insert x Nb).encard := (Set.encard_insert_of_notMem hx).symm
    _ ≤ (base ends w S ∅ x (w e)).encard := Set.encard_le_encard hsub

open scoped Classical in
-- A vertex stores at most `k` edges.
private theorem card_stored_le (hw : Function.Injective w) (x : V) (k : ℕ) :
    #{f ∈ S | x ∈ ends f ∧ #(lighterAt ends w S x f) < k} ≤ k := by
  have h := ForMathlib.Finset.card_filter_card_lt_le {f ∈ S | x ∈ ends f} w hw.injOn k
  simp only [filter_filter] at h
  convert h
  simp only [lighterAt]

open scoped Classical in
/-- The lists before the first phase ([ChongHanLam2001], §4, Phase 0): every vertex stores
the edges at it with fewer than `k` lighter edges at it, which are its `k` lightest edges
when weights are distinct. Its threshold is the weight of the lightest edge left out, and
`⊤` if none is. -/
noncomputable def initial (ends : E → Sym2 V) (w : E → W) (S : Finset E) (k : ℕ) :
    State V E W where
  darts := {d ∈ S.biUnion fun e => (ends e).toFinset.image (Prod.mk e) |
    #(lighterAt ends w S d.2 d.1) < k}
  group := ∅
  live := Set.univ
  threshold x := ({f ∈ S | x ∈ ends f ∧ k ≤ #(lighterAt ends w S x f)}).inf
    fun f => (w f : WithTop W)

theorem mem_darts_initial {k : ℕ} {e : E} {x : V} :
    (e, x) ∈ (initial ends w S k).darts ↔
      e ∈ S ∧ x ∈ ends e ∧ #(lighterAt ends w S x e) < k := by
  classical
  simp [initial, and_assoc]

/-- An edge with fewer than `k` lighter edges at a vertex is stored there by the initial
lists when it is in `S` and has the vertex as an end. -/
theorem mem_darts_initial_of_lt {k : ℕ} {e : E} {x : V}
    (hk : e ∈ S → x ∈ ends e → #(lighterAt ends w S x e) < k) :
    (e, x) ∈ (initial ends w S k).darts ↔ e ∈ S ∧ x ∈ ends e := by
  rw [mem_darts_initial]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hk h.1 h.2⟩⟩

theorem group_initial (k : ℕ) : (initial ends w S k).group = ∅ := by
  simp only [initial]

open scoped Classical in
theorem threshold_initial (k : ℕ) (x : V) :
    (initial ends w S k).threshold x =
      ({f ∈ S | x ∈ ends f ∧ k ≤ #(lighterAt ends w S x f)}).inf fun f => (w f : WithTop W) := by
  simp only [initial]

/-- A vertex at which `k` cuts no edge has no threshold in the initial lists. -/
theorem threshold_initial_eq_top {k : ℕ} {x : V}
    (hk : ∀ e ∈ S, x ∈ ends e → #(lighterAt ends w S x e) < k) :
    (initial ends w S k).threshold x = ⊤ := by
  classical
  rw [threshold_initial,
    Finset.filter_eq_empty_iff.2 fun f hf h => absurd h.2 (not_le.2 (hk f hf h.1)),
    Finset.inf_empty]

/-- For distinct weights, the initial lists satisfy the requirements for the empty forest,
on a graph without loops and parallel edges, when the size bound is at most `k + 1`. -/
theorem requirements_initial (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) {k : ℕ} (hN : N ≤ k + 1) :
    Requirements ends w S N ∅ k (initial ends w S k) where
  group_subset := subset_rfl
  external {e x} hd := by
    obtain ⟨he, hx, -⟩ := mem_darts_initial.1 hd
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hx
    refine ⟨he, Set.mem_univ _, y, hy, fun hj => hloop e he ?_⟩
    rw [hy, joins_empty_iff.1 hj]
    exact Sym2.mk_isDiag_iff.2 rfl
  unique _ _ h := h
  card_le u := by
    classical
    have hinj : Set.InjOn Prod.fst
        {d | d ∈ (initial ends w S k).darts ∧ Joins ends (∅ : Set E) u d.2} := by
      rintro ⟨e, x⟩ ⟨-, hx⟩ ⟨f, y⟩ ⟨-, hy⟩ (rfl : e = f)
      have hux : u = x := joins_empty_iff.1 hx
      have huy : u = y := joins_empty_iff.1 hy
      rw [← hux, ← huy]
    have hsub : Prod.fst '' {d | d ∈ (initial ends w S k).darts ∧
        Joins ends (∅ : Set E) u d.2} ⊆
        ({f ∈ S | u ∈ ends f ∧ #(lighterAt ends w S u f) < k} : Finset E) := by
      rintro _ ⟨⟨e, x⟩, ⟨hd, hx⟩, rfl⟩
      obtain rfl := joins_empty_iff.1 hx
      exact mem_coe.2 (mem_filter.2 (mem_darts_initial.1 hd))
    change {d | d ∈ (initial ends w S k).darts ∧ Joins ends (∅ : Set E) u d.2}.ncard ≤ k
    rw [← hinj.ncard_image]
    exact (Set.ncard_le_ncard hsub).trans
      ((Set.ncard_coe_finset _).trans_le (card_stored_le hw u k))
  mem_of_light {x y e} he hxy _ _ hlight := by
    refine mem_darts_initial.2 ⟨he, hxy ▸ Sym2.mem_mk_left x y, ?_⟩
    have hlt := Nat.cast_lt.1
      ((card_lighterAt_add_one_le_encard_base (w := w) hloop hpar x e).trans_lt hlight)
    omega
  heavy_of_not_isPrimary {e x} hd hsec := by
    refine absurd (fun f hf a b c d hab hcd hac hbd => ?_) hsec
    rw [joins_empty_iff.1 hac, joins_empty_iff.1 hbd, ← hcd] at hab
    rw [hpar (mem_coe.2 (mem_darts_initial.1 hd).1) (mem_coe.2 hf) hab]
  threshold_heavy {u α} _ hth := by
    classical
    intro hlight
    rw [threshold_initial] at hth
    set T := {f ∈ S | u ∈ ends f ∧ k ≤ #(lighterAt ends w S u f)}
    have hT : T.Nonempty := by
      by_contra hT
      rw [not_nonempty_iff_eq_empty.1 hT, Finset.inf_empty] at hth
      exact WithTop.top_ne_coe hth
    obtain ⟨f, hf, heq⟩ := exists_mem_eq_inf T hT fun f => (w f : WithTop W)
    have hα : α = w f := WithTop.coe_injective (hth.symm.trans heq)
    have hlt := Nat.cast_lt.1
      ((card_lighterAt_add_one_le_encard_base (w := w) hloop hpar u f).trans_lt (hα ▸ hlight))
    have hk := (mem_filter.1 hf).2.2
    omega
  threshold_le {u x y e} _ hux he hxy _ hd _ := by
    classical
    obtain rfl := joins_empty_iff.1 hux
    refine Finset.inf_le (mem_filter.2 ⟨he, hxy ▸ Sym2.mem_mk_left u y, ?_⟩)
    by_contra hk
    exact hd (mem_darts_initial.2 ⟨he, hxy ▸ Sym2.mem_mk_left u y, not_le.1 hk⟩)

/-! ### Examples -/

-- Thread 1: on a graph without loops and parallel edges, the lightest edge at each vertex
-- is a first stage. This instantiates the requirements with lists of length one.
private example (hw : Function.Injective w) (hloop : ∀ e ∈ S, ¬(ends e).IsDiag)
    (hpar : Set.InjOn ends S) :
    IsStaged ends w S (fun _ => output w (initial ends w S 1)) 1 :=
  Requirements.isStaged_succ (upTo_zero (E := E) _ ▸ requirements_initial hw hloop hpar le_rfl)
    .zero rfl

-- A loop is stored by the initial lists and leaves no tree, so R1 fails.
private example : ¬Requirements (fun _ : Unit => s((), ())) (fun _ => (0 : ℕ)) {()} 2 ∅ 1
    (initial (fun _ : Unit => s((), ())) (fun _ => (0 : ℕ)) {()} 1) := fun h => by
  obtain ⟨-, -, y, -, hy⟩ := h.external (e := ()) (x := ())
    (mem_darts_initial.2 ⟨mem_singleton_self _, Sym2.mem_mk_left _ _, by simp [lighterAt]⟩)
  exact hy (Joins.refl _)

-- Of two parallel edges the initial lists of length two store the heavier one, which is
-- light and not primary, so R3 fails.
private example : ¬Requirements (fun _ : Fin 2 => s((0 : Fin 2), 1)) id univ 3 ∅ 2
    (initial (fun _ : Fin 2 => s((0 : Fin 2), 1)) id univ 2) := fun h =>
  h.heavy_of_not_isPrimary (e := 1) (x := 0)
    (mem_darts_initial.2 ⟨mem_univ _, Sym2.mem_mk_left _ _,
      (card_le_card (t := {0}) fun f hf => by
        simpa [Fin.lt_def] using (mem_lighterAt.1 hf).2.2).trans_lt (by simp)⟩)
    (fun hp => absurd (hp 0 (mem_univ _) 0 1 0 1 rfl rfl (Joins.refl _) (Joins.refl _))
      (by decide))
    ((Set.encard_le_encard (Set.subset_univ _)).trans_lt (by
      simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (show (2 : ℕ) < 3 by decide)))

end Initial

end Cslib.Algorithms.ChongHanLam
