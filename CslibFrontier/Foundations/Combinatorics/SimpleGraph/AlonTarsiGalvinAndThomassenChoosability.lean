/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.ErdosRubinTaylor
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.KonigAndKernels
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.Thomassen

import CslibFrontier.Foundations.Combinatorics.BipartiteStableMatching

/-!
# Graph List Coloring, Simple Bipartite List Edge Coloring, and Array List Selection

This module proves list edge-coloring upper bounds for bipartite pair sets with finite endpoint
types and finite simple bipartite graphs. It also proves an independent array list-selection
theorem with one color per cell and distinct colors within each row and column. Dinitz's problem
motivates the array result. The module re-exports the algebraic and combinatorial developments
listed below. The `assert_not_exists Real` guard checks that the module has no `Real` dependency.

* `AlonTarsi`: `IsProperListColoring`, `IsSizeChoosable`, `IsChoosable`, `GraphOrientation`,
  `orientationPoly`, `eulerianSubdigraphs`, `evenEulerianCount`, `oddEulerianCount`,
  `coeff_arcOutdeg_orientationPoly`, `alon_tarsi_isSizeChoosable`,
  `bipartite_oddEulerianCount_eq_zero_and_choosable`, `isChoosable_of_degenerate`,
  `cycleGraph_even_isChoosable_two_and_odd_not`, and `gridGraph_choosability`.
* `ErdosRubinTaylor`: `bipCompleteGraph_isChoosable_iff_lt_pow`,
  `erdos_rubin_taylor_choose_not_isChoosable`, and
  `bipCompleteGraph_two_four_and_three_three_exact`.
* `KonigAndKernels`: `GraphOrientation.IsKernel`, `GraphOrientation.IsKernelPerfect`,
  `isSizeChoosable_of_isKernelPerfect`, `bipMaxDegree`, and `konig_bipartite_edgeColoring`.
* `Thomassen`: `IsThomassenReducible`, `thomassen_reducible_list_colorable`,
  `isChoosable_five_and_boundary_three_of_isThomassenReducible`, `wheelGraph`, `octahedronGraph`,
  `icosahedronGraph`, and `wheel_completeBipartite_octahedron_icosahedron_choosable`.

The list edge-coloring proofs use the orientation and kernel argument from Galvin's proof
[Galvin1995]. The stable-matching kernel comes from
`Cslib.Combinatorics.exists_indexedStableBipartiteMatching`. Both bounds use a nonempty color
type for the total maps on ambient pairs.

Parallel edge copies are outside these graph models. A pair set contains each ordered endpoint
pair at most once, and a `SimpleGraph` has at most one edge per unordered vertex pair. The
line-graph orientation is antisymmetric, allowing at most one arc direction between two edge
vertices. Two differently colored parallel copies would share both endpoints, so the two
endpoint rules would give opposite arc directions.

The independent array result selects one color from each finite list in an `n × n` array when
every list has size at least `n`. Selections are distinct within each row and column. The color
type may be empty when `n = 0`.

## Main results

* `Cslib.Combinatorics.Choosability.galvin_bipartite_list_edgeColoring`: For finite endpoint types
  `A` and `B` and a nonempty color type, a list assignment on all of `A × B` with lists of size
  at least `bipMaxDegree E` on `E : Finset (A × B)` admits a coloring on all of `A × B` that is
  proper and respects the lists on `E`.
* `Cslib.Combinatorics.Choosability.galvin_simpleGraph_edgeChoosable_maxDegree`: For a bipartite
  `SimpleGraph` `G` on a finite vertex type `V` and a nonempty color type, a list assignment on
  all unordered vertex pairs `Sym2 V` with lists of size at least `G.maxDegree` on the edges
  admits a coloring on all of `Sym2 V` that is proper and respects the lists on the edges.
* `Cslib.Combinatorics.Choosability.dinitz_list_latin_square`: Independent array list selection.
  From an `n × n` array of finite lists of size at least `n`, select one color from each cell's
  list so that colors are distinct within each row and column. The color type may be empty when
  `n = 0`.

## References

* [AlonTarsi1992]
* [ErdosRubinTaylor1979]
* [GaleShapley1962]
* [Galvin1995]
* [Konig1916]
* [Thomassen1994]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

universe u

private def bipLineGraph {A B : Type u} (E : Finset (A × B)) : SimpleGraph {e // e ∈ E} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.val.fst = e₂.val.fst ∨ e₁.val.snd = e₂.val.snd)
  symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

private def galvinOrientation {A B : Type u} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (col : A × B → ℕ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂) :
    GraphOrientation (bipLineGraph E) where
  arc e₁ e₂ := decide (e₁ ≠ e₂ ∧
    ((e₁.val.fst = e₂.val.fst ∧ col e₁.val < col e₂.val) ∨
     (e₁.val.snd = e₂.val.snd ∧ col e₂.val < col e₁.val)))
  arc_irrefl _ := by simp
  arc_antisymm e₁ e₂ h := by
    have ⟨hne, hd⟩ := of_decide_eq_true h
    simp only [decide_eq_false_iff_not, not_and]
    intro _ hc
    rcases hd with ⟨hf1, _⟩ | ⟨hs1, _⟩ <;> rcases hc with ⟨hf2, _⟩ | ⟨hs2, _⟩
    · omega
    · exact hne (Subtype.ext (Prod.ext hf1 hs2.symm))
    · exact hne (Subtype.ext (Prod.ext hf2.symm hs1))
    · omega
  adj_iff_arc e₁ e₂ := by
    simp only [decide_eq_true_eq, bipLineGraph]
    refine ⟨fun ⟨hne, hsh⟩ => ?_, by grind⟩
    have hcne := hcol_prop _ e₁.property _ e₂.property (fun h => hne (Subtype.ext h)) hsh
    grind

/-- Using Galvin's argument [Galvin1995], a bipartite pair set `E : Finset (A × B)` with finite
endpoint types `A` and `B` admits a proper list edge coloring from a nonempty color type. The
list assignment and the resulting coloring are total on `A × B`. Only edges in `E` need lists
of size at least `bipMaxDegree E`, and only those edges must respect the lists and properness. -/
theorem galvin_bipartite_list_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {α : Type*} [Nonempty α]
    (E : Finset (A × B)) (L : A × B → Finset α)
    (hL : ∀ e ∈ E, bipMaxDegree E ≤ (L e).card) :
    ∃ c : A × B → α, (∀ e ∈ E, c e ∈ L e) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → c e₁ ≠ c e₂ := by
  classical
  obtain ⟨col, hcol_lt, hcol_prop⟩ := konig_bipartite_edgeColoring E
  let D := galvinOrientation E col hcol_prop
  have hkp : D.IsKernelPerfect := fun S => by
    obtain ⟨M, hMS, hML, hMR, hstab⟩ := exists_indexedStableBipartiteMatching S
      (fun e => e.val.fst) (fun e => e.val.snd)
      (ltA := fun _ e f => col e.val < col f.val)
      (ltB := fun _ e f => col f.val < col e.val)
      (fun _ _ _ _ _ _ _ _ => Nat.lt_trans)
      (fun e _ f _ hleft hne => Nat.lt_or_gt_of_ne <|
        hcol_prop _ e.property _ f.property (fun h => hne (Subtype.ext h)) (Or.inl hleft))
      (fun _ _ _ _ _ _ _ _ h₁ h₂ => Nat.lt_trans h₂ h₁)
      (fun e _ f _ hright hne => (Nat.lt_or_gt_of_ne <|
        hcol_prop _ e.property _ f.property (fun h => hne (Subtype.ext h)) (Or.inr hright)).symm)
    refine ⟨M, hMS, fun e he f hf => by_contra fun h => ?_, fun e heS heM => ?_⟩
    · obtain ⟨hne, ⟨hleft, _⟩ | ⟨hright, _⟩⟩ :=
        of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
      · exact hne (hML he hf hleft)
      · exact hne (hMR he hf hright)
    · obtain ⟨f, hf, hpref⟩ := hstab e heS heM
      exact ⟨f, hf, decide_eq_true ⟨fun h => heM (h ▸ hf), hpref⟩⟩
  obtain ⟨c_sub, hc_mem, hc_adj⟩ := (isSizeChoosable_of_isKernelPerfect D hkp).exists_listColoring
      (fun e : {e // e ∈ E} => L e.val) fun e => by
    have hle := Finset.card_le_card_of_injOn (fun e' : {e // e ∈ E} => col e'.val)
      (s := Finset.univ.filter fun e' => D.arc e e' = true)
      (t := (Finset.range (bipMaxDegree E)).erase (col e.val))
      (fun e' he' => Finset.mem_erase.2 ⟨by
          have := of_decide_eq_true (Finset.mem_filter.1 he').2
          grind,
        Finset.mem_range.2 (hcol_lt _ e'.property)⟩)
      (fun e₁ h1 e₂ h2 hc => by_contra fun hne => hcol_prop _ e₁.property _ e₂.property
        (fun h => hne (Subtype.ext h)) (by
          have ⟨_, d1⟩ := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
          have ⟨_, d2⟩ := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
          grind) hc)
    have := Finset.card_erase_add_one (Finset.mem_range.2 (hcol_lt _ e.property))
    have := Finset.card_range (bipMaxDegree E)
    have := hL e.val e.property
    grind [GraphOrientation.arcOutdeg]
  exact ⟨fun e => if he : e ∈ E then c_sub ⟨e, he⟩ else ‹Nonempty α›.some,
    fun e he => by simp [he, hc_mem ⟨e, he⟩], fun e₁ he₁ e₂ he₂ hne hsh => by
      simpa only [he₁, he₂, ↓reduceDIte] using
        hc_adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨fun h => hne (congrArg Subtype.val h), hsh⟩⟩

private lemma bipMaxDegree_le_of_mapsTo {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {d : ℕ}
    (hA : ∀ a : A, ∃ T : Finset B, T.card ≤ d ∧ ∀ p ∈ E, p.fst = a → p.snd ∈ T)
    (hB : ∀ b : B, ∃ T : Finset A, T.card ≤ d ∧ ∀ p ∈ E, p.snd = b → p.fst ∈ T) :
    bipMaxDegree E ≤ d :=
  max_le
    (Finset.sup_le fun a _ => let ⟨_, hTd, hm⟩ := hA a
      (Finset.card_le_card_of_injOn Prod.snd (fun p hp => by grind)
        fun _ _ _ _ _ => by grind).trans hTd)
    (Finset.sup_le fun b _ => let ⟨_, hTd, hm⟩ := hB b
      (Finset.card_le_card_of_injOn Prod.fst (fun p hp => by grind)
        fun _ _ _ _ _ => by grind).trans hTd)

/-- Using Galvin's argument [Galvin1995], a bipartite simple graph `G` on a finite vertex type `V`
admits a proper list edge coloring from a nonempty color type. The list assignment and the
resulting coloring are total on the unordered vertex pairs `Sym2 V`. Only edges of `G` need lists
of size at least `G.maxDegree`, and only those edges must respect the lists and properness. -/
theorem galvin_simpleGraph_edgeChoosable_maxDegree {V : Type u} [Fintype V]
    {α : Type*} [Nonempty α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (L : Sym2 V → Finset α)
    (hL : ∀ e ∈ G.edgeFinset, G.maxDegree ≤ (L e).card) :
    ∃ c : Sym2 V → α, (∀ e ∈ G.edgeFinset, c e ∈ L e) ∧
      ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset,
        e₁ ≠ e₂ → (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂ := by
  classical
  obtain ⟨part⟩ := hbip
  let E : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ part p.1 = 0
  have hrep {e} (he : e ∈ G.edgeFinset) : ∃ p ∈ E, s(p.1, p.2) = e := by
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.1 he
    match hu : part u, hv : part v with
    | 0, _ => exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hu⟩, rfl⟩
    | 1, 0 => exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm, hv⟩, Sym2.eq_swap⟩
    | 1, 1 => exact absurd (hu.trans hv.symm) (part.valid hadj)
  have hmax_le : bipMaxDegree E ≤ G.maxDegree := bipMaxDegree_le_of_mapsTo
    (fun a => ⟨G.neighborFinset a, G.card_neighborFinset_eq_degree a ▸ G.degree_le_maxDegree a,
      fun p hp hpa => (G.mem_neighborFinset a p.2).2 (hpa ▸ (Finset.mem_filter.1 hp).2.1)⟩)
    (fun b => ⟨G.neighborFinset b, G.card_neighborFinset_eq_degree b ▸ G.degree_le_maxDegree b,
      fun p hp hpb => (G.mem_neighborFinset b p.1).2 (hpb ▸ (Finset.mem_filter.1 hp).2.1.symm)⟩)
  obtain ⟨c_pair, hc_mem, hc_prop⟩ :=
    galvin_bipartite_list_edgeColoring E (fun p => L s(p.1, p.2)) fun p hp =>
      hmax_le.trans (hL s(p.1, p.2) (G.mem_edgeFinset.2 (Finset.mem_filter.1 hp).2.1))
  refine ⟨fun e => if he : e ∈ G.edgeFinset then c_pair (hrep he).choose else ‹Nonempty α›.some,
    fun e he => by
      simpa only [he, ↓reduceDIte, (hrep he).choose_spec.2] using hc_mem _ (hrep he).choose_spec.1,
    fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ => ?_⟩
  have ⟨hp₁, hs₁⟩ := (hrep he₁).choose_spec
  have ⟨hp₂, hs₂⟩ := (hrep he₂).choose_spec
  simpa only [he₁, he₂, ↓reduceDIte] using hc_prop _ hp₁ _ hp₂
    (fun h => hne (hs₁.symm.trans (h ▸ hs₂)))
    (by grind [part.valid (Finset.mem_filter.1 hp₁).2.1, part.valid (Finset.mem_filter.1 hp₂).2.1])

/-- Independent array list selection motivated by Dinitz's problem. From an `n × n` array of
finite lists of size at least `n`, select one color from each cell's list so that the selected
colors are distinct within each row and column. The color type may be empty when `n = 0`.
See [Galvin1995] for background. -/
theorem dinitz_list_latin_square {α : Type*} (n : ℕ)
    (L : Fin n → Fin n → Finset α) (hL : ∀ i j : Fin n, n ≤ (L i j).card) :
    ∃ M : Fin n → Fin n → α,
      (∀ i j : Fin n, M i j ∈ L i j) ∧
      (∀ (i j₁ j₂ : Fin n), j₁ ≠ j₂ → M i j₁ ≠ M i j₂) ∧
      (∀ (i₁ i₂ j : Fin n), i₁ ≠ i₂ → M i₁ j ≠ M i₂ j) := by
  classical
  rcases n with _ | n
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · have : Nonempty α :=
      ⟨(Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos n) (hL 0 0))).choose⟩
    have hmax : bipMaxDegree (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) ≤ n + 1 :=
      bipMaxDegree_le_of_mapsTo (fun _ => ⟨Finset.univ, by simp⟩) (fun _ => ⟨Finset.univ, by simp⟩)
    obtain ⟨c, hm, hp⟩ := galvin_bipartite_list_edgeColoring Finset.univ (fun p => L p.1 p.2)
      fun p _ => hmax.trans (hL p.1 p.2)
    exact ⟨fun i j => c (i, j), fun i j => hm _ (by simp),
      fun i j₁ j₂ h => hp _ (by simp) _ (by simp) (by simp [h]) (Or.inl rfl),
      fun i₁ i₂ j h => hp _ (by simp) _ (by simp) (by simp [h]) (Or.inr rfl)⟩

end Cslib.Combinatorics.Choosability
