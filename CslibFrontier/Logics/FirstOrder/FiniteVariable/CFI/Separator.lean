/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.General
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
import CslibFrontier.Logics.FirstOrder.FiniteVariable.ColorRefinement
import CslibFrontier.Logics.FirstOrder.FiniteVariable.WeisfeilerLeman

/-!
# Seymour–Thomas havens and finite-variable indistinguishability of general CFI graphs

A **haven** of order `t` (`SimpleGraph.Haven B t`) in a simple graph `B : SimpleGraph V` assigns to
every separator `S : Finset V` of cardinality strictly less than `t` a nonempty connected component
`β S` of `B - S` such that `β S' ⊆ β S` whenever `S ⊆ S'` and `S'.card < t` (Seymour and Thomas,
1993).

Given a haven of order `t ≥ 2 * d + 3` in a finite simple graph `B`, Duplicator wins the infinite
`(d + 1)`-pebble bijective game between `cfiGraphOn B 0` and `cfiGraphOn B (Pi.single u₀ 1)`
(`Cslib.Logic.FO.bijPebbleWinsForever_cfiGraphOn_zero_single`), generalizing the `K_m` lower bound
of `CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI` to arbitrary base graphs
([CaiFurerImmerman1992], Section 6; [Hella1996]).

* **Invariant.** A position `(S, a, b)` lies in `cfiHavenInvariant H u₀` when there exist a twisted
  base vertex `u ∈ H.β (baseSupport S a)` and a fiber-preserving graph isomorphism
  `φ : cfiGraphOn B (Pi.single u 1) ≃g cfiGraphOn B (Pi.single u₀ 1)` carrying `(a i).castAway u`
  to `b i` for every `i ∈ S`. Because both `SimpleGraph.Iso.refl` and `cfiSingleWalkIso` preserve
  `CFIVertexOn.fiber`, the invariant yields Duplicator's win in the fiber-colored bijective pebble
  game (`Cslib.Logic.FO.bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single`), from which the
  uncolored `Language.graph` version (`Cslib.Logic.FO.bijPebbleWinsForever_cfiGraphOn_zero_single`)
  follows by forgetting colors (`Cslib.Logic.FO.bijPebbleWinsForever_graph_of_coloredGraph`).
* **Fiberwise gluing.** When Spoiler lifts pebble `j`, the remaining pebbles cover a base separator
  `T := baseSupport (S \ {j}) a` of size at most `2 * d`, with `u ∈ H.β T`. For each base vertex
  `v` (resp. edge `e`), `T_v = insert v T` (resp. `T_e = T ∪ e.toFinset`) has size at most
  `2 * d + 2 < t`, so the haven supplies `u_v ∈ H.β T_v ⊆ H.β T` (resp. `u_e ∈ H.β T_e ⊆ H.β T`)
  and a walk `p_v` (resp. `p_e`) to `u` avoiding `T`. Gluing the fiber-preserving walk-twist
  isomorphisms `cfiSingleWalkIso p_v` and `cfiSingleWalkIso p_e` fiberwise yields a global bijection
  `CFIVertexOn B 0 ≃ CFIVertexOn B (Pi.single u 1)` that agrees with `castAway` on all remaining
  pebbles and shifts the twist into `H.β (T ∪ c.support)` for every move `c`.
* **Logical and `k`-WL consequences.** Whenever `B` is connected and admits a haven of order
  `t ≥ 2 * d + 3`, any two twist functions `f, g : V → ZMod 2` yield CFI graphs with identical
  `d`-WL histograms in every round (`wlHistogram_cfiGraphOn_eq`), Duplicator's infinite bijective
  `(d + 1)`-pebble game win (`bijPebbleWinsForever_cfiGraphOn_empty`), and agreement on all
  `C^{d+1}` and `FO^{d+1}` sentences (`realize_countingFormula_cfiGraphOn_iff`,
  `realize_formula_cfiGraphOn_iff`).

## Main definitions

* `SimpleGraph.Haven`: a Seymour-Thomas haven of order `t` in a simple graph `B`.
* `SimpleGraph.Haven.top`: the canonical haven of order `t ≤ Fintype.card V` on the complete graph
  `⊤ : SimpleGraph V`.
* `Cslib.Logic.FO.coloredGraphLanguage`, `Cslib.Logic.FO.coloredGraphStructure`: the first-order
  language and structure of vertex-colored simple graphs.

## Main results

* `Cslib.ForMathlib.SimpleGraph.Haven.le_card`: a haven of order `t` on a finite type forces
  `t ≤ Fintype.card V`.
* `Cslib.Logic.FO.partialIsoOn_coloredGraph_iff`,
  `Cslib.Logic.FO.bijPebbleWinsForever_graph_of_coloredGraph`: characterization of partial
  isomorphisms between vertex-colored graphs and color-forgetting reduction to `Language.graph`.
* `Cslib.Logic.FO.bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single`: Duplicator wins the
  infinite fiber-preserving `(d + 1)`-pebble bijective game between `cfiGraphOn B 0` and
  `cfiGraphOn B (Pi.single u₀ 1)` colored by `CFIVertexOn.fiber`.
* `Cslib.Logic.FO.bijPebbleWinsForever_cfiGraphOn_zero_single`: Duplicator wins the infinite
  `(d + 1)`-pebble bijective game between `cfiGraphOn B 0` and `cfiGraphOn B (Pi.single u₀ 1)`
  whenever `B` has a haven of order `t ≥ 2 * d + 3` and `u₀ ∈ H.β ∅`.
* `Cslib.Logic.FO.wlHistogram_cfiGraphOn_eq`,
  `Cslib.Logic.FO.bijPebbleWinsForever_cfiGraphOn_empty`,
  `Cslib.Logic.FO.realize_countingFormula_cfiGraphOn_iff`,
  `Cslib.Logic.FO.realize_formula_cfiGraphOn_iff`: `d`-WL, bijective game, `C^{d+1}`, and
  `FO^{d+1}` indistinguishability of `cfiGraphOn B f` and `cfiGraphOn B g`.
* `Cslib.Logic.FO.exists_nonisomorphic_cfiGraphOn_of_haven`: packaging a connected graph `B` with a
  haven of order `t ≥ 2 * d + 3` into a pair of non-isomorphic graphs on
  `Fin (Fintype.card (CFIVertexOn B 0))` that are indistinguishable by `(d + 1)`-pebble bijective
  games, `d`-WL, and `C^{d+1}`.

## References

* P. D. Seymour and R. Thomas, *Graph searching and a min-max theorem for tree-width*, Journal of
  Combinatorial Theory, Series B, 58(1):22-33, 1993.
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6.
* [L. Hella, *Logical hierarchies in PTIME*][Hella1996].
-/

public section

namespace SimpleGraph

/-- A Seymour-Thomas **haven** of order `t` in a simple graph `B`: for every separator
`S : Finset V` of size strictly less than `t`, `β S` is a nonempty connected component of `B - S`,
and `β S' ⊆ β S` whenever `S ⊆ S'` and `S'.card < t`. -/
structure Haven {V : Type*} (B : SimpleGraph V) (t : ℕ) where
  /-- The distinguished connected component of `B - S` for separators `S` with `S.card < t`. -/
  β : Finset V → Set V
  /-- Every vertex in `β S` avoids the separator `S`. -/
  disjoint : ∀ {S : Finset V}, S.card < t → ∀ v ∈ β S, v ∉ S
  /-- `β S` is nonempty whenever `S.card < t`. -/
  nonempty : ∀ {S : Finset V}, S.card < t → (β S).Nonempty
  /-- Any two vertices in `β S` are connected by a walk avoiding `S`. -/
  connected : ∀ {S : Finset V}, S.card < t →
    ∀ u ∈ β S, ∀ v ∈ β S, ∃ p : B.Walk u v, ∀ x ∈ p.support, x ∉ S
  /-- `β S` is closed under edges to vertices outside `S` (making it a connected component of
  `B - S`). -/
  closed : ∀ {S : Finset V}, S.card < t →
    ∀ {u v : V}, u ∈ β S → v ∉ S → B.Adj u v → v ∈ β S
  /-- Monotonicity (antitonicity in `S`): enlarging a separator shrinks the chosen component. -/
  anti : ∀ {S S' : Finset V}, S ⊆ S' → S'.card < t → β S' ⊆ β S

namespace Haven

variable {V : Type*} {B : SimpleGraph V} {t : ℕ}

/-- When `0 < t`, the empty separator yields a distinguished vertex in `H.β ∅`. -/
theorem exists_mem_empty (H : B.Haven t) (ht : 0 < t) : ∃ u : V, u ∈ H.β ∅ :=
  H.nonempty (by simpa only [Finset.card_empty] using ht)

/-- The complete graph `⊤ : SimpleGraph V` admits a haven of every order `t ≤ Fintype.card V`,
sending each separator `S` to its complement `{v | v ∉ S}`. -/
def top [Fintype V] (t : ℕ) (ht : t ≤ Fintype.card V) : (⊤ : SimpleGraph V).Haven t where
  β S := {v | v ∉ S}
  disjoint _ _ hv := hv
  nonempty {S} hS := by
    have hcard : S.card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]
      exact lt_of_lt_of_le hS ht
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨v, hv⟩
  connected _ u hu v hv := by
    rcases eq_or_ne u v with rfl | huv
    · exact ⟨.nil, by simpa using hu⟩
    · refine ⟨.cons huv .nil, fun x hx => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> assumption
  closed {_} _ {_ _} _ hv _ := hv
  anti hsub _ _ hv hS := hv (hsub hS)

/-- Characterization of membership in `(Haven.top t ht).β S`. -/
@[simp] theorem mem_top_β [Fintype V] {t : ℕ} (ht : t ≤ Fintype.card V) (S : Finset V) (v : V) :
    v ∈ (Haven.top t ht).β S ↔ v ∉ S :=
  Iff.rfl

end Haven

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph.Haven

/-- A haven of order `t` on a finite vertex type forces `t ≤ Fintype.card V`. -/
theorem le_card {V : Type*} [Fintype V] {B : SimpleGraph V} {t : ℕ} (H : B.Haven t) :
    t ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  have huniv : (Finset.univ : Finset V).card < t := by rwa [Finset.card_univ]
  obtain ⟨v, hv⟩ := H.nonempty huniv
  exact H.disjoint huniv v hv (Finset.mem_univ v)

end Cslib.ForMathlib.SimpleGraph.Haven

open FirstOrder Language Structure SimpleGraph

namespace Cslib.Logic.FO

universe u

/-! ### First-order language of vertex-colored simple graphs -/

section ColoredGraph

/-- The first-order language of vertex-colored simple graphs over a color type `C`: a unary
relation symbol for each color `c : C` and a single binary adjacency relation symbol. -/
@[expose] def coloredGraphLanguage (C : Type u) : FirstOrder.Language.{0, u} where
  Functions _ := PEmpty
  Relations
    | 1 => C
    | 2 => PUnit
    | _ => PEmpty

/-- The `coloredGraphLanguage C`-structure of a simple graph `G` with vertex coloring `col`. -/
@[expose, instance_reducible] def coloredGraphStructure {V : Type*} {C : Type u}
    (G : SimpleGraph V) (col : V → C) :
    (coloredGraphLanguage C).Structure V where
  funMap {_} f := PEmpty.elim f
  RelMap {n} r x :=
    match n, r with
    | 0, r => PEmpty.elim r
    | 1, c => col (x 0) = c
    | 2, PUnit.unit => G.Adj (x 0) (x 1)
    | _ + 3, r => PEmpty.elim r

/-- A partial isomorphism between vertex-colored simple graphs in `coloredGraphLanguage C` is
precisely a color-preserving partial graph isomorphism on the placed pebbles. -/
theorem partialIsoOn_coloredGraph_iff {V W : Type*} {C : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} {colG : V → C} {colH : W → C}
    {k : ℕ} {S : Set (Fin k)} {a : Fin k → V} {b : Fin k → W} :
    @PartialIsoOn (coloredGraphLanguage C) V W
        (coloredGraphStructure G colG) (coloredGraphStructure H colH) k S a b ↔
      (∀ i ∈ S, colG (a i) = colH (b i)) ∧
      (∀ i ∈ S, ∀ j ∈ S, (a i = a j ↔ b i = b j) ∧ (G.Adj (a i) (a j) ↔ H.Adj (b i) (b j))) := by
  let := coloredGraphStructure G colG
  let := coloredGraphStructure H colH
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi j hj => ⟨h.eq_iff i hi j hj, ?_⟩⟩
    · have hrel := h.relMap_iff (l := 1) (colG (a i)) (fun _ => i) (fun _ => hi)
      exact (hrel.1 rfl).symm
    · exact h.relMap_iff (l := 2) PUnit.unit ![i, j] (fun t => match t with
        | ⟨0, _⟩ => hi
        | ⟨1, _⟩ => hj)
  · rintro ⟨hcol, hgraph⟩
    refine ⟨fun i hi j hj => (hgraph i hi j hj).1, fun {l} R f hf => ?_⟩
    match l, R with
    | 0, r => exact PEmpty.elim r
    | 1, c =>
      change colG (a (f 0)) = c ↔ colH (b (f 0)) = c
      rw [hcol (f 0) (hf 0)]
    | 2, PUnit.unit =>
      exact (hgraph (f 0) (hf 0) (f 1) (hf 1)).2
    | _ + 3, r => exact PEmpty.elim r

/-- Forgetting vertex colors turns a winning strategy in the colored infinite bijective pebble
game into a winning strategy in the uncolored `Language.graph` bijective pebble game. -/
theorem bijPebbleWinsForever_graph_of_coloredGraph {V W : Type*} {C : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} {colG : V → C} {colH : W → C}
    {k : ℕ} {S : Set (Fin k)} {a : Fin k → V} {b : Fin k → W}
    (hwin : @BijPebbleWinsForever (coloredGraphLanguage C) V W
      (coloredGraphStructure G colG) (coloredGraphStructure H colH) k S a b) :
    (letI := G.structure; letI := H.structure; BijPebbleWinsForever Language.graph S a b) := by
  let := coloredGraphStructure G colG
  let := coloredGraphStructure H colH
  obtain ⟨I, hI, hIS⟩ := genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.1 hwin
  let := G.structure
  let := H.structure
  exact IsGenPebbleBackAndForth.genPebbleWinsForever (I := I)
    ⟨fun h => partialIsoOn_graph_iff.2 (partialIsoOn_coloredGraph_iff.1 (hI.partialIsoOn h)).2,
      hI.step⟩ hIS

end ColoredGraph

/-! ### Back-and-forth invariant from a Seymour–Thomas haven -/

section HavenGame

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]

omit [Fintype V] in
private theorem cfiZeroAwayOn (u : V) :
    ∀ v ≠ u, (0 : V → ZMod 2) v = (Pi.single u 1 : V → ZMod 2) v :=
  fun v hv => by simp only [Pi.zero_apply, Pi.single_eq_of_ne hv]

omit [Fintype V] in
private theorem cfiSingleAwayOn (u : V) :
    ∀ v ≠ u, (Pi.single u 1 : V → ZMod 2) v = (0 : V → ZMod 2) v :=
  fun v hv => by simp only [Pi.zero_apply, Pi.single_eq_of_ne hv]

private theorem castAwayOn_congr {f g : V → ZMod 2} {u : V} {hfg : ∀ v ≠ u, f v = g v}
    {x y : CFIVertexOn B f} (hxy : x = y) (hx : u ∉ x.support) (hy : u ∉ y.support) :
    x.castAway u hfg hx = y.castAway u hfg hy := by
  subst hxy
  rfl

private def fiberSupport
    (fib : V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})) : Finset V :=
  match fib with
  | .inl v => {v}
  | .inr (.inl e) => e.val.toFinset
  | .inr (.inr e) => e.val.toFinset

private theorem support_eq_fiberSupport {f : V → ZMod 2} (x : CFIVertexOn B f) :
    x.support = fiberSupport x.fiber := by
  cases x <;>
    simp only [fiberSupport, CFIVertexOn.fiber_gadget, CFIVertexOn.fiber_edge,
      CFIVertexOn.fiber_apex, CFIVertexOn.support_gadget, CFIVertexOn.support_edge,
      CFIVertexOn.support_apex]

omit [Fintype V] [DecidableRel B.Adj] in
private theorem card_fiberSupport_le_two
    (fib : V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})) :
    (fiberSupport fib).card ≤ 2 := by
  rcases fib with v | e | e
  · simp [fiberSupport]
  · exact (Sym2.card_toFinset_of_not_isDiag e.val (B.not_isDiag_of_mem_edgeSet e.property)).le
  · exact (Sym2.card_toFinset_of_not_isDiag e.val (B.not_isDiag_of_mem_edgeSet e.property)).le

open Classical in
private noncomputable def baseSupport {d : ℕ} {f : V → ZMod 2}
    (S : Set (Fin (d + 1))) (a : Fin (d + 1) → CFIVertexOn B f) : Finset V :=
  (Finset.univ.filter fun i : Fin (d + 1) => i ∈ S).biUnion fun i => (a i).support

private theorem mem_baseSupport_iff {d : ℕ} {f : V → ZMod 2}
    {S : Set (Fin (d + 1))} {a : Fin (d + 1) → CFIVertexOn B f} {v : V} :
    v ∈ baseSupport S a ↔ ∃ i ∈ S, v ∈ (a i).support := by
  classical
  simp [baseSupport]

private theorem support_subset_baseSupport {d : ℕ} {f : V → ZMod 2}
    {S : Set (Fin (d + 1))} {a : Fin (d + 1) → CFIVertexOn B f} {i : Fin (d + 1)} (hi : i ∈ S) :
    (a i).support ⊆ baseSupport S a := fun _ hv =>
  mem_baseSupport_iff.2 ⟨i, hi, hv⟩

private theorem baseSupport_empty {d : ℕ} {f : V → ZMod 2} (a : Fin (d + 1) → CFIVertexOn B f) :
    baseSupport (∅ : Set (Fin (d + 1))) a = ∅ := by
  ext v
  simp [mem_baseSupport_iff]

private theorem baseSupport_mono {d : ℕ} {f : V → ZMod 2}
    {S₁ S₂ : Set (Fin (d + 1))} (h : S₁ ⊆ S₂) (a : Fin (d + 1) → CFIVertexOn B f) :
    baseSupport S₁ a ⊆ baseSupport S₂ a := fun _ hv => by
  obtain ⟨i, hi, hvi⟩ := mem_baseSupport_iff.1 hv
  exact mem_baseSupport_iff.2 ⟨i, h hi, hvi⟩

private theorem baseSupport_insert_update {d : ℕ} {f : V → ZMod 2}
    (S : Set (Fin (d + 1))) (a : Fin (d + 1) → CFIVertexOn B f)
    (j : Fin (d + 1)) (c : CFIVertexOn B f) :
    baseSupport (insert j S) (Function.update a j c) =
      baseSupport (S \ {j}) a ∪ c.support := by
  ext v
  simp only [mem_baseSupport_iff, Finset.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl | hiS, hvi⟩
    · exact Or.inr (by simpa [Function.update_self] using hvi)
    · rcases eq_or_ne i j with rfl | hij
      · exact Or.inr (by simpa [Function.update_self] using hvi)
      · exact Or.inl ⟨i, ⟨hiS, hij⟩, by simpa [Function.update_of_ne hij] using hvi⟩
  · rintro (⟨i, ⟨hiS, hij⟩, hvi⟩ | hvc)
    · exact ⟨i, Or.inr hiS, by simpa [Function.update_of_ne hij] using hvi⟩
    · exact ⟨j, Or.inl rfl, by simpa [Function.update_self] using hvc⟩

private theorem card_baseSupport_le {d : ℕ} {f : V → ZMod 2}
    (S : Set (Fin (d + 1))) (a : Fin (d + 1) → CFIVertexOn B f) :
    (baseSupport S a).card ≤ 2 * (d + 1) := by
  have hsub : baseSupport S a ⊆ Finset.univ.biUnion fun i => (a i).support := fun v hv => by
    obtain ⟨i, -, hvi⟩ := mem_baseSupport_iff.1 hv
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hvi⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => (a i).card_support_le_two).trans ?_
  simp [Nat.mul_comm]

private theorem card_baseSupport_sdiff_singleton_le {d : ℕ} {f : V → ZMod 2}
    (S : Set (Fin (d + 1))) (a : Fin (d + 1) → CFIVertexOn B f) (j : Fin (d + 1)) :
    (baseSupport (S \ {j}) a).card ≤ 2 * d := by
  have hsub : baseSupport (S \ {j}) a ⊆ (Finset.univ.erase j).biUnion fun i => (a i).support :=
    fun v hv => by
      obtain ⟨i, ⟨-, hij⟩, hvi⟩ := mem_baseSupport_iff.1 hv
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩, hvi⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => (a i).card_support_le_two).trans ?_
  simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.mul_comm]

/-- The fiber-preserving back-and-forth invariant for the `(d + 1)`-pebble bijective game between
`cfiGraphOn B 0` and `cfiGraphOn B (Pi.single u₀ 1)` driven by a haven `H : B.Haven t`. -/
private def cfiHavenInvariant {d t : ℕ} (H : B.Haven t) (u₀ : V) (S : Set (Fin (d + 1)))
    (a : Fin (d + 1) → CFIVertexOn B 0) (b : Fin (d + 1) → CFIVertexOn B (Pi.single u₀ 1)) :
    Prop :=
  ∃ (u : V) (φ : cfiGraphOn B (Pi.single u 1) ≃g cfiGraphOn B (Pi.single u₀ 1)),
    (∀ x, (φ x).fiber = x.fiber) ∧
      u ∈ H.β (baseSupport S a) ∧
      ∀ i ∈ S, ∀ hi : u ∉ (a i).support, b i = φ ((a i).castAway u (cfiZeroAwayOn u) hi)

/-- Gluing per-fiber walk-twist isomorphisms `cfiSingleWalkIso (pf fib)` into a global bijection
`CFIVertexOn B 0 ≃ CFIVertexOn B (Pi.single u 1)`. -/
private noncomputable def fiberWalkEquiv {u : V}
    (uf : V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet}) → V)
    (pf : ∀ fib, B.Walk (uf fib) u) (hnot : ∀ fib, uf fib ∉ fiberSupport fib) :
    CFIVertexOn B 0 ≃ CFIVertexOn B (Pi.single u 1) :=
  let gTo (x : CFIVertexOn B 0) : CFIVertexOn B (Pi.single u 1) :=
    cfiSingleWalkIso (pf x.fiber)
      (x.castAway (uf x.fiber) (cfiZeroAwayOn (uf x.fiber))
        (by rw [support_eq_fiberSupport]; exact hnot x.fiber))
  let gInv (y : CFIVertexOn B (Pi.single u 1)) : CFIVertexOn B 0 :=
    ((cfiSingleWalkIso (pf y.fiber)).symm y).castAway (uf y.fiber) (cfiSingleAwayOn (uf y.fiber))
      (by rw [support_cfiSingleWalkIso_symm, support_eq_fiberSupport]; exact hnot y.fiber)
  have hgTo_fiber (x : CFIVertexOn B 0) : (gTo x).fiber = x.fiber := by
    simp only [gTo, fiber_cfiSingleWalkIso, CFIVertexOn.fiber_castAway]
  have hgInv_fiber (y : CFIVertexOn B (Pi.single u 1)) : (gInv y).fiber = y.fiber := by
    simp only [gInv, CFIVertexOn.fiber_castAway, fiber_cfiSingleWalkIso_symm]
  have hgTo_eq {x : CFIVertexOn B 0} {fib} (hf : x.fiber = fib) :
      gTo x = cfiSingleWalkIso (pf fib)
        (x.castAway (uf fib) (cfiZeroAwayOn (uf fib))
          (by rw [support_eq_fiberSupport, hf]; exact hnot fib)) := by
    subst hf
    rfl
  have hgInv_eq {y : CFIVertexOn B (Pi.single u 1)} {fib} (hf : y.fiber = fib) :
      gInv y = ((cfiSingleWalkIso (pf fib)).symm y).castAway (uf fib) (cfiSingleAwayOn (uf fib))
        (by
          rw [support_cfiSingleWalkIso_symm, support_eq_fiberSupport, hf]
          exact hnot fib) := by
    subst hf
    rfl
  { toFun := gTo
    invFun := gInv
    left_inv := fun x => by
      rw [hgInv_eq (hgTo_fiber x)]
      have hinv : (cfiSingleWalkIso (pf x.fiber)).symm (gTo x) =
          x.castAway (uf x.fiber) (cfiZeroAwayOn (uf x.fiber))
            (by rw [support_eq_fiberSupport]; exact hnot x.fiber) :=
        RelIso.symm_apply_apply _ _
      rw [castAwayOn_congr hinv _
        (by
          rw [CFIVertexOn.support_castAway, support_eq_fiberSupport]
          exact hnot x.fiber)]
      exact CFIVertexOn.castAway_castAway _ _
    right_inv := fun y => by
      rw [hgTo_eq (hgInv_fiber y)]
      dsimp only [gInv]
      rw [CFIVertexOn.castAway_castAway, RelIso.apply_symm_apply] }

private theorem isBijPebbleBackAndForth_cfiHavenInvariant {d t : ℕ} (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) (u₀ : V) :
    (letI := coloredGraphStructure (cfiGraphOn B 0) CFIVertexOn.fiber
     letI := coloredGraphStructure (cfiGraphOn B (Pi.single u₀ 1)) CFIVertexOn.fiber
     IsBijPebbleBackAndForth
       (coloredGraphLanguage (V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})))
       (cfiHavenInvariant (d := d) H u₀)) := by
  let := coloredGraphStructure (cfiGraphOn B 0) CFIVertexOn.fiber
  let := coloredGraphStructure (cfiGraphOn B (Pi.single u₀ 1)) CFIVertexOn.fiber
  refine ⟨fun {S a b} hI => ?_, fun {S a b} hI j => ?_⟩
  · obtain ⟨u, φ, hφ_fiber, hu_mem, hmap⟩ := hI
    have hcardS : (baseSupport S a).card < t := (card_baseSupport_le S a).trans_lt (by omega)
    have hsupp : ∀ i ∈ S, u ∉ (a i).support := fun i hi hu =>
      H.disjoint hcardS u hu_mem (support_subset_baseSupport hi hu)
    refine partialIsoOn_coloredGraph_iff.2 ⟨fun i hiS => ?_, fun i hiS j hjS => ?_⟩
    · rw [hmap i hiS (hsupp i hiS), hφ_fiber, CFIVertexOn.fiber_castAway]
    · rw [hmap i hiS (hsupp i hiS), hmap j hjS (hsupp j hjS), φ.injective.eq_iff,
        CFIVertexOn.castAway_inj, φ.map_adj_iff, cfiGraphOn_adj_castAway_iff]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · obtain ⟨u, φ, hφ_fiber, hu_mem, hmap⟩ := hI
    let T : Finset V := baseSupport (S \ {j}) a
    have hcardS : (baseSupport S a).card < t := (card_baseSupport_le S a).trans_lt (by omega)
    have hcardT : T.card ≤ 2 * d := card_baseSupport_sdiff_singleton_le S a j
    have hcardT_lt : T.card < t := hcardT.trans_lt (by omega)
    have huT : u ∈ H.β T := H.anti (baseSupport_mono Set.sdiff_subset a) hcardS hu_mem
    have hcard_f
        (fib : V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})) :
        (T ∪ fiberSupport fib).card < t := by
      have hle := card_fiberSupport_le_two fib
      have hun := Finset.card_union_le T (fiberSupport fib)
      omega
    have hfib_spec
        (fib : V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})) :
        ∃ (u' : V) (p : B.Walk u' u),
          u' ∈ H.β (T ∪ fiberSupport fib) ∧ ∀ x ∈ p.support, x ∉ T := by
      obtain ⟨u', hu'⟩ := H.nonempty (hcard_f fib)
      obtain ⟨p, hp⟩ :=
        H.connected hcardT_lt u' (H.anti Finset.subset_union_left (hcard_f fib) hu') u huT
      exact ⟨u', p, hu', hp⟩
    let uf fib : V := (hfib_spec fib).choose
    let pf fib : B.Walk (uf fib) u := (hfib_spec fib).choose_spec.choose
    have huf_mem fib : uf fib ∈ H.β (T ∪ fiberSupport fib) :=
      (hfib_spec fib).choose_spec.choose_spec.1
    have hpf_avoid fib : ∀ x ∈ (pf fib).support, x ∉ T :=
      (hfib_spec fib).choose_spec.choose_spec.2
    have huf_notMem fib : uf fib ∉ fiberSupport fib := fun h =>
      H.disjoint (hcard_f fib) (uf fib) (huf_mem fib) (Finset.mem_union_right T h)
    refine ⟨(fiberWalkEquiv uf pf huf_notMem).trans φ.toEquiv, fun c => ?_⟩
    have hsupp_eq : baseSupport (insert j S) (Function.update a j c) = T ∪ c.support :=
      baseSupport_insert_update S a j c
    have hc_notMem : uf c.fiber ∉ c.support := by
      rw [support_eq_fiberSupport]
      exact huf_notMem c.fiber
    refine ⟨uf c.fiber, (cfiSingleWalkIso (pf c.fiber)).trans φ,
      fun x => by rw [RelIso.trans_apply, hφ_fiber, fiber_cfiSingleWalkIso],
      hsupp_eq ▸ (support_eq_fiberSupport c).symm ▸ huf_mem c.fiber, fun i hiS hi => ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, RelIso.trans_apply,
        castAwayOn_congr (Function.update_self i c a) hi hc_notMem]
      rfl
    · have hiS' : i ∈ S := Set.mem_of_mem_insert_of_ne hiS hij
      have hdisj : ∀ z ∈ (pf c.fiber).support, z ∉ (a i).support := fun z hz hza =>
        hpf_avoid c.fiber z hz (support_subset_baseSupport (S := S \ {j}) ⟨hiS', hij⟩ hza)
      have hui : u ∉ (a i).support := hdisj u (pf c.fiber).end_mem_support
      have hu'i : uf c.fiber ∉ (a i).support := hdisj (uf c.fiber) (pf c.fiber).start_mem_support
      rw [Function.update_of_ne hij, RelIso.trans_apply,
        castAwayOn_congr (Function.update_of_ne hij c a) hi hu'i,
        cfiSingleWalkIso_castAway_of_disjoint (pf c.fiber) (cfiZeroAwayOn (uf c.fiber))
          (cfiZeroAwayOn u) (a i) hdisj,
        hmap i hiS' hui]

end HavenGame

/-! ### Main indistinguishability results for general CFI graphs -/

section MainResults

variable {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]

/-- **Fiber-preserving haven-driven bijective pebble-game lower bound**: if `B` admits a
Seymour-Thomas haven `H` of order `t ≥ 2 * d + 3` and `u₀ ∈ H.β ∅`, then Duplicator wins the
infinite fiber-preserving `(d + 1)`-pebble bijective game from `∅` between `cfiGraphOn B 0` and
`cfiGraphOn B (Pi.single u₀ 1)` colored by `CFIVertexOn.fiber`. -/
theorem bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single {d t : ℕ} (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) {u₀ : V} (hu₀ : u₀ ∈ H.β ∅)
    (a : Fin (d + 1) → CFIVertexOn B 0) (b : Fin (d + 1) → CFIVertexOn B (Pi.single u₀ 1)) :
    (letI := coloredGraphStructure (cfiGraphOn B 0) CFIVertexOn.fiber
     letI := coloredGraphStructure (cfiGraphOn B (Pi.single u₀ 1)) CFIVertexOn.fiber
     BijPebbleWinsForever
       (coloredGraphLanguage (V ⊕ ({e : Sym2 V // e ∈ B.edgeSet} ⊕ {e : Sym2 V // e ∈ B.edgeSet})))
       ∅ a b) := by
  let := coloredGraphStructure (cfiGraphOn B 0) CFIVertexOn.fiber
  let := coloredGraphStructure (cfiGraphOn B (Pi.single u₀ 1)) CFIVertexOn.fiber
  exact (isBijPebbleBackAndForth_cfiHavenInvariant H ht u₀).genPebbleWinsForever
    ⟨u₀, SimpleGraph.Iso.refl, fun _ => rfl, by rwa [baseSupport_empty],
      fun _ hi => False.elim hi⟩

/-- **Haven-driven bijective pebble-game lower bound**: if `B` admits a Seymour-Thomas haven `H`
of order `t ≥ 2 * d + 3` and `u₀ ∈ H.β ∅`, then Duplicator wins the infinite `(d + 1)`-pebble
bijective game from `∅` between `cfiGraphOn B 0` and `cfiGraphOn B (Pi.single u₀ 1)`. -/
theorem bijPebbleWinsForever_cfiGraphOn_zero_single {d t : ℕ} (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) {u₀ : V} (hu₀ : u₀ ∈ H.β ∅)
    (a : Fin (d + 1) → CFIVertexOn B 0) (b : Fin (d + 1) → CFIVertexOn B (Pi.single u₀ 1)) :
    (letI := (cfiGraphOn B 0).structure; letI := (cfiGraphOn B (Pi.single u₀ 1)).structure
      BijPebbleWinsForever Language.graph ∅ a b) :=
  bijPebbleWinsForever_graph_of_coloredGraph
    (bijPebbleWinsForever_coloredGraph_cfiGraphOn_zero_single H ht hu₀ a b)

private theorem wlHistogram_cfiGraphOn_eq_zero {d t : ℕ} (hB : B.Connected) (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) (f : V → ZMod 2) (n : ℕ) :
    (cfiGraphOn B f).wlHistogram d n = (cfiGraphOn B 0).wlHistogram d n := by
  have hV : 3 ≤ Fintype.card V := by
    have := Cslib.ForMathlib.SimpleGraph.Haven.le_card H
    omega
  obtain ⟨u₀, hu₀⟩ := H.exists_mem_empty (by omega)
  obtain ⟨x₀⟩ := CFIVertexOn.nonempty_of_connected hB (by omega) (0 : V → ZMod 2)
  obtain ⟨x₁⟩ := CFIVertexOn.nonempty_of_connected hB (by omega) (Pi.single u₀ 1)
  have h01 : (cfiGraphOn B 0).wlHistogram d n = (cfiGraphOn B (Pi.single u₀ 1)).wlHistogram d n :=
    (bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq (a := fun _ : Fin (d + 1) => x₀)
      (b := fun _ : Fin (d + 1) => x₁)).1
      (bijPebbleWinsForever_cfiGraphOn_zero_single H ht hu₀ _ _) n
  by_cases hsum0 : ∑ v, f v = 0
  · obtain ⟨e⟩ := nonempty_iso_cfiGraphOn_of_sum_eq hB
      (show ∑ v, f v = ∑ v, (0 : V → ZMod 2) v by simp [hsum0])
    exact (e.wlHistogram_eq d n).symm
  · obtain ⟨e⟩ := nonempty_iso_cfiGraphOn_of_sum_eq hB
      ((Fin.eq_one_of_ne_zero _ hsum0).trans (Fintype.sum_pi_single' u₀ (1 : ZMod 2)).symm)
    exact (e.wlHistogram_eq d n).symm.trans h01.symm

/-- **General CFI `d`-WL indistinguishability**: if `B` is connected and admits a haven of order
`t ≥ 2 * d + 3`, then any two twist functions `f, g : V → ZMod 2` produce CFI graphs with identical
`d`-WL histograms in every round `n`. -/
theorem wlHistogram_cfiGraphOn_eq {d t : ℕ} (hB : B.Connected) (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) (f g : V → ZMod 2) (n : ℕ) :
    (cfiGraphOn B f).wlHistogram d n = (cfiGraphOn B g).wlHistogram d n :=
  (wlHistogram_cfiGraphOn_eq_zero hB H ht f n).trans
    (wlHistogram_cfiGraphOn_eq_zero hB H ht g n).symm

/-- Whenever `B` is connected and admits a haven of order `t ≥ 2 * d + 3`, Duplicator wins the
infinite `(d + 1)`-pebble bijective game from `∅` between `cfiGraphOn B f` and `cfiGraphOn B g`. -/
theorem bijPebbleWinsForever_cfiGraphOn_empty {d t : ℕ} (hB : B.Connected) (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) {f g : V → ZMod 2}
    (a : Fin (d + 1) → CFIVertexOn B f) (b : Fin (d + 1) → CFIVertexOn B g) :
    (letI := (cfiGraphOn B f).structure; letI := (cfiGraphOn B g).structure
      BijPebbleWinsForever Language.graph ∅ a b) :=
  bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq.2 (wlHistogram_cfiGraphOn_eq hB H ht f g)

/-- Whenever `B` is connected and admits a haven of order `t ≥ 2 * d + 3`, `cfiGraphOn B f` and
`cfiGraphOn B g` satisfy the same `C^{d+1}` sentences. -/
theorem realize_countingFormula_cfiGraphOn_iff {d t : ℕ} (hB : B.Connected) (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) {f g : V → ZMod 2}
    {φ : FiniteVariable.CountingFormula Language.graph (d + 1)} (hφ : φ.freeVars = ∅)
    (a : Fin (d + 1) → CFIVertexOn B f) (b : Fin (d + 1) → CFIVertexOn B g) :
    (letI := (cfiGraphOn B f).structure; φ.Realize a) ↔
      (letI := (cfiGraphOn B g).structure; φ.Realize b) :=
  realize_countingFormula_iff_of_wlHistogram_eq
    (wlHistogram_cfiGraphOn_eq hB H ht f g φ.quantifierRank) le_rfl hφ a b

/-- Whenever `B` is connected and admits a haven of order `t ≥ 2 * d + 3`, `cfiGraphOn B f` and
`cfiGraphOn B g` satisfy the same `FO^{d+1}` sentences. -/
theorem realize_formula_cfiGraphOn_iff {d t : ℕ} (hB : B.Connected) (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) {f g : V → ZMod 2}
    {φ : FiniteVariable.Formula Language.graph (d + 1)} (hφ : φ.freeVars = ∅)
    (a : Fin (d + 1) → CFIVertexOn B f) (b : Fin (d + 1) → CFIVertexOn B g) :
    (letI := (cfiGraphOn B f).structure; φ.Realize a) ↔
      (letI := (cfiGraphOn B g).structure; φ.Realize b) := by
  let := (cfiGraphOn B f).structure
  let := (cfiGraphOn B g).structure
  exact (bijPebbleWinsForever_cfiGraphOn_empty hB H ht a b).pebbleWinsForever.realize_iff
    (by simp [hφ])

/-- Packaging a connected base graph `B` with a haven of order `t ≥ 2 * d + 3` into two
non-isomorphic simple graphs on `Fin (Fintype.card (CFIVertexOn B 0))` that are indistinguishable
by the infinite `(d + 1)`-pebble bijective game, `d`-WL in every round, and all `C^{d+1}`
sentences. -/
theorem exists_nonisomorphic_cfiGraphOn_of_haven {d t : ℕ} (hB : B.Connected) (H : B.Haven t)
    (ht : 2 * d + 3 ≤ t) :
    ∃ (G G' : SimpleGraph (Fin (Fintype.card (CFIVertexOn B 0)))),
      IsEmpty (G ≃g G') ∧
        (∀ a b : Fin (d + 1) → Fin (Fintype.card (CFIVertexOn B 0)),
          @BijPebbleWinsForever Language.graph _ _ G.structure G'.structure (d + 1) ∅ a b) ∧
        (∀ n, G.wlHistogram d n = G'.wlHistogram d n) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph (d + 1),
          φ.freeVars = ∅ →
            ∀ a b : Fin (d + 1) → Fin (Fintype.card (CFIVertexOn B 0)),
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  have hV : 3 ≤ Fintype.card V := by
    have := Cslib.ForMathlib.SimpleGraph.Haven.le_card H
    omega
  have hdeg : ∀ v : V, ∃ w : V, B.Adj v w := fun v => by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact B.mem_support.1 (hB.preconnected.support_eq_univ.symm ▸ Set.mem_univ v)
  obtain ⟨u₀, hu₀⟩ := H.exists_mem_empty (by omega)
  have hcard_eq :
      Fintype.card (CFIVertexOn B 0) = Fintype.card (CFIVertexOn B (Pi.single u₀ 1)) := by
    rw [card_cfiVertexOn_eq B hdeg, card_cfiVertexOn_eq B hdeg]
  let e₀ : Fin (Fintype.card (CFIVertexOn B 0)) ≃ CFIVertexOn B 0 :=
    (Fintype.equivFin (CFIVertexOn B 0)).symm
  let e₁ : Fin (Fintype.card (CFIVertexOn B 0)) ≃ CFIVertexOn B (Pi.single u₀ 1) :=
    (Fintype.equivFinOfCardEq hcard_eq.symm).symm
  let G : SimpleGraph (Fin (Fintype.card (CFIVertexOn B 0))) := (cfiGraphOn B 0).comap e₀
  let G' : SimpleGraph (Fin (Fintype.card (CFIVertexOn B 0))) :=
    (cfiGraphOn B (Pi.single u₀ 1)).comap e₁
  let φ₀ : G ≃g cfiGraphOn B 0 := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
  let φ₁ : G' ≃g cfiGraphOn B (Pi.single u₀ 1) := { toEquiv := e₁, map_rel_iff' := Iff.rfl }
  have hnoniso : IsEmpty (cfiGraphOn B 0 ≃g cfiGraphOn B (Pi.single u₀ 1)) := by
    refine isEmpty_iso_cfiGraphOn_of_sum_ne hB ?_
    simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single']
    decide
  have hwl : ∀ n, G.wlHistogram d n = G'.wlHistogram d n := fun n =>
    (φ₀.wlHistogram_eq d n).symm.trans
      ((wlHistogram_cfiGraphOn_eq hB H ht 0 (Pi.single u₀ 1) n).trans (φ₁.wlHistogram_eq d n))
  obtain ⟨x₀⟩ := CFIVertexOn.nonempty_of_connected hB (by omega) (0 : V → ZMod 2)
  have : Nonempty (Fin (Fintype.card (CFIVertexOn B 0))) := ⟨e₀.symm x₀⟩
  refine ⟨G, G', ⟨fun ψ => hnoniso.false ((φ₀.symm.trans ψ).trans φ₁)⟩,
    fun a b => (@bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq _ _ _ _ G G' d a b).2 hwl,
    hwl, forall_realize_countingFormula_empty_iff_wlHistogram_eq.2 hwl⟩

end MainResults

end Cslib.Logic.FO
