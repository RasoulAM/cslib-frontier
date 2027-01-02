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
# Graph List Coloring, Indexed Bipartite List Edge Coloring, and Array List Selection

This module proves a list edge-coloring bound for finite sets of bipartite edge IDs, allowing
parallel edges and arbitrary endpoint types, with specializations to pair sets and simple graphs.
It also proves independent array list selection with one color per cell and distinct colors
within each row and column, motivated by Dinitz's problem. The module re-exports the developments
listed below. The `assert_not_exists Real` guard checks that the module has no `Real` dependency.

* `AlonTarsi`: `IsProperListColoring`, `IsSizeChoosable`, `IsChoosable`,
  `orientationPoly`, `eulerianSubdigraphs`, `evenEulerianCount`, `oddEulerianCount`,
  `coeff_arcOutdeg_orientationPoly`, `alon_tarsi_isSizeChoosable`,
  `bipartite_oddEulerianCount_eq_zero_and_choosable`, `isChoosable_of_degenerate`,
  `cycleGraph_even_isChoosable_two_and_odd_not`, and `gridGraph_choosability`.
* `ErdosRubinTaylor`: `bipCompleteGraph_isChoosable_iff_lt_pow`,
  `erdos_rubin_taylor_choose_not_isChoosable`, and
  `bipCompleteGraph_two_four_and_three_three_exact`.
* `KonigAndKernels`: `Cslib.ForMathlib.SimpleGraph.GraphOrientation.IsKernel`,
  `Cslib.ForMathlib.SimpleGraph.GraphOrientation.IsKernelPerfect`,
  `isSizeChoosable_of_isKernelPerfect`, `bipMaxDegree`, and `konig_bipartite_edgeColoring`.
* `Thomassen`: `IsThomassenReducible`, `thomassen_reducible_list_colorable`,
  `isChoosable_five_and_boundary_three_of_isThomassenReducible`, `wheelGraph`, `octahedronGraph`,
  `icosahedronGraph`, and `wheel_completeBipartite_octahedron_icosahedron_choosable`.

The indexed proof adapts the orientation argument of Galvin [Galvin1995], Theorem 4.1.
It obtains a common palette from the endpoint degree bounds by indexed Kőnig coloring and
selects one color per edge. Galvin's Theorem 4.1 starts from a proper edge coloring and gives
multichoosability. The two opposite endpoint orders give both arc directions on parallel edges.
Kernels come from `Cslib.Combinatorics.exists_indexedStableBipartiteMatching`.

The independent array result selects one color from each finite list in an `n × n` array when
every list has size at least `n`. Selections are distinct within each row and column. The color
type may be empty when `n = 0`.

## Main results

* `Cslib.Combinatorics.Choosability.galvin_bipartite_indexed_list_edgeColoring`: A finite set
  of bipartite edge IDs of incidence degree at most `Δ` on either side admits a proper edge
  coloring from lists of size at least `Δ`. A nonempty color type allows a total map on the IDs.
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

/-- Galvin's orientation argument [Galvin1995], Theorem 4.1, yields a list edge coloring
of a finite set `E` of bipartite edge IDs from lists of size at least `Δ`. Each endpoint
on either side is incident to at most `Δ` IDs. Distinct IDs may have the same two endpoints.
The indexed Kőnig coloring supplies the common palette, and the proof selects one color per
edge. The nonempty color type allows a total coloring on the ambient IDs. -/
theorem galvin_bipartite_indexed_list_edgeColoring {ι A B α : Type*}
    [DecidableEq A] [DecidableEq B] [Nonempty α]
    (E : Finset ι) (left : ι → A) (right : ι → B) (Δ : ℕ) (L : ι → Finset α)
    (hleft : ∀ a, (E.filter fun e => left e = a).card ≤ Δ)
    (hright : ∀ b, (E.filter fun e => right e = b).card ≤ Δ)
    (hL : ∀ e ∈ E, Δ ≤ (L e).card) :
    ∃ c : ι → α, (∀ e ∈ E, c e ∈ L e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (left e = left f ∨ right e = right f) → c e ≠ c f := by
  classical
  obtain ⟨col, hcol_lt, hcol_prop⟩ :=
    (bipartite_indexed_edgeColoring_iff E left right Δ).2 ⟨hleft, hright⟩
  let arc (e f : ι) : Prop :=
    (left e = left f ∧ col e < col f) ∨ (right e = right f ∧ col f < col e)
  have hkp (S : Finset ι) (hSE : S ⊆ E) : ∃ M : Finset ι, M ⊆ S ∧
      (∀ e ∈ M, ∀ f ∈ M, ¬ arc e f) ∧ (∀ e ∈ S, e ∉ M → ∃ f ∈ M, arc e f) := by
    obtain ⟨M, hMS, hML, hMR, hstab⟩ := exists_indexedStableBipartiteMatching S left right
      (ltA := fun _ e f => col e < col f) (ltB := fun _ e f => col f < col e)
      (fun _ _ _ _ _ _ _ _ => Nat.lt_trans)
      (fun e he f hf h hne => Nat.lt_or_gt_of_ne <|
        hcol_prop e (hSE he) f (hSE hf) hne (Or.inl h))
      (fun _ _ _ _ _ _ _ _ h₁ h₂ => Nat.lt_trans h₂ h₁)
      (fun e he f hf h hne => (Nat.lt_or_gt_of_ne <|
        hcol_prop e (hSE he) f (hSE hf) hne (Or.inr h)).symm)
    refine ⟨M, hMS, ?_, hstab⟩
    intro e he f hf h
    rcases h with ⟨hl, hlt⟩ | ⟨hr, hlt⟩
    · exact (Nat.ne_of_lt hlt) (congrArg col (hML he hf hl))
    · exact (Nat.ne_of_lt hlt).symm (congrArg col (hMR he hf hr))
  obtain ⟨c, hc_mem, hc_arc⟩ := exists_listColoring_of_kernelPerfect E arc hkp L fun e he => by
    -- Colors of out-neighbors lie in the common palette with the color of e removed.
    let _ : DecidablePred (arc e) := fun _ => Classical.propDecidable _
    have hle := Finset.card_le_card_of_injOn col
      (s := E.filter (arc e)) (t := (Finset.range Δ).erase (col e))
      (fun f hf => by
        obtain ⟨hfE, h⟩ := Finset.mem_filter.1 hf
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (hcol_lt f hfE)⟩
        rcases h with ⟨_, hlt⟩ | ⟨_, hlt⟩
        · exact (Nat.ne_of_lt hlt).symm
        · exact Nat.ne_of_lt hlt)
      (fun f hf g hg hc => by
        obtain ⟨hfE, haf⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
        obtain ⟨hgE, hag⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
        by_contra hne
        apply hcol_prop f hfE g hgE hne _ hc
        -- On opposite sides the colors lie strictly on opposite sides of the color of e.
        rcases haf with ⟨hfl, hlt⟩ | ⟨hfr, hlt⟩ <;>
          rcases hag with ⟨hgl, hgt⟩ | ⟨hgr, hgt⟩
        · exact Or.inl (hfl.symm.trans hgl)
        · omega
        · omega
        · exact Or.inr (hfr.symm.trans hgr))
    have hpalette := Finset.card_erase_add_one (Finset.mem_range.2 (hcol_lt e he))
    rw [Finset.card_range] at hpalette
    exact (Nat.add_le_add_right hle 1).trans (hpalette.trans_le (hL e he))
  refine ⟨c, hc_mem, fun e he f hf hne hsh => ?_⟩
  rcases Nat.lt_or_gt_of_ne (hcol_prop e he f hf hne hsh) with hlt | hlt <;>
    rcases hsh with hl | hr
  · exact hc_arc e he f hf (Or.inl ⟨hl, hlt⟩)
  · exact (hc_arc f hf e he (Or.inr ⟨hr.symm, hlt⟩)).symm
  · exact (hc_arc f hf e he (Or.inl ⟨hl.symm, hlt⟩)).symm
  · exact hc_arc e he f hf (Or.inr ⟨hr, hlt⟩)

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
  obtain ⟨hleft, hright⟩ := (bipMaxDegree_le_iff (E := E)).1 le_rfl
  exact galvin_bipartite_indexed_list_edgeColoring E Prod.fst Prod.snd (bipMaxDegree E) L
    hleft hright hL

-- These two IDs have the same endpoints and saturate both degree bounds.
private example : ∃ c : ℕ → ℕ, (∀ e ∈ Finset.range 2, c e ∈ Finset.range 2) ∧ c 0 ≠ c 1 := by
  have hdegree (a : ℕ) : ((Finset.range 2).filter fun _ => (0 : ℕ) = a).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range 2)
  obtain ⟨c, hc, hne⟩ := galvin_bipartite_indexed_list_edgeColoring
    (Finset.range 2) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 2 (fun _ => Finset.range 2)
    hdegree hdegree (fun _ _ => (Finset.card_range 2).ge)
  exact ⟨c, hc, hne 0 (by decide) 1 (by decide) (by decide) (Or.inl rfl)⟩

-- The same parallel IDs cannot both use the only color in a shared singleton list.
private example : ¬ ∃ c : ℕ → ℕ, (∀ e ∈ Finset.range 2, c e ∈ ({0} : Finset ℕ)) ∧
    c 0 ≠ c 1 := by
  rintro ⟨c, hc, hne⟩
  exact hne ((Finset.mem_singleton.1 (hc 0 (by decide))).trans
    (Finset.mem_singleton.1 (hc 1 (by decide))).symm)

-- The empty edge set admits a total coloring at degree zero.
private example : ∃ c : ℕ → Unit, ∀ e ∈ (∅ : Finset ℕ), c e ∈ (∅ : Finset Unit) := by
  obtain ⟨c, hc, _⟩ := galvin_bipartite_indexed_list_edgeColoring
    (∅ : Finset ℕ) id id 0 (fun _ => (∅ : Finset Unit)) (by simp) (by simp) (by simp)
  exact ⟨c, hc⟩

private lemma bipMaxDegree_le_of_mapsTo {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {d : ℕ}
    (hA : ∀ a : A, ∃ T : Finset B, T.card ≤ d ∧ ∀ p ∈ E, p.fst = a → p.snd ∈ T)
    (hB : ∀ b : B, ∃ T : Finset A, T.card ≤ d ∧ ∀ p ∈ E, p.snd = b → p.fst ∈ T) :
    bipMaxDegree E ≤ d :=
  bipMaxDegree_le_iff.2
    ⟨fun a => let ⟨_, hTd, hm⟩ := hA a
      (Finset.card_le_card_of_injOn Prod.snd (fun p hp => by grind)
        fun _ _ _ _ _ => by grind).trans hTd,
    fun b => let ⟨_, hTd, hm⟩ := hB b
      (Finset.card_le_card_of_injOn Prod.fst (fun p hp => by grind)
        fun _ _ _ _ _ => by grind).trans hTd⟩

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
