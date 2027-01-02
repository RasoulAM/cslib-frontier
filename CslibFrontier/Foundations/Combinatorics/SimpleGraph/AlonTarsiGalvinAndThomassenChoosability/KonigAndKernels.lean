/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndexedEdgeColoring
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Orientation

/-!
# Kernel-Perfect Orientations and Bipartite Pair-Set Edge Coloring

This module develops digraph kernels and shows that finite sets of bipartite endpoint pairs
admit proper edge colorings with palette size equal to their maximum degree, without a
`Real` dependency. The coloring uses Kőnig's alternating-path color swaps [Konig1916].
The one-color list-coloring argument follows the kernel method of Bondy–Boppana–Siegel
as used by Galvin [Galvin1995].
This module re-exports the indexed coloring criterion, which allows parallel edges.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.GraphOrientation.IsKernel`,
  `Cslib.ForMathlib.SimpleGraph.GraphOrientation.IsKernelPerfect`: digraph kernels and
  kernel-perfect orientations.
* `Cslib.Combinatorics.Choosability.bipMaxDegree`: maximum degree of a finite bipartite edge set.

## Main results

* `Cslib.Combinatorics.Choosability.exists_listColoring_of_kernelPerfect`: the kernel
  list-coloring argument for a relation on a finite set.
* `Cslib.Combinatorics.Choosability.isSizeChoosable_of_isKernelPerfect`: the one-color kernel
  argument specialized to simple-graph orientations.
* `Cslib.Combinatorics.Choosability.bipartite_indexed_edgeColoring_iff`: the endpoint degree
  criterion for coloring indexed bipartite edges.
* `Cslib.Combinatorics.Choosability.konig_bipartite_edgeColoring`: proper edge coloring of a
  finite bipartite pair set with its maximum degree as the palette size.

## References

* [Galvin1995]
* [Konig1916]
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.SimpleGraph.GraphOrientation

universe u

/-- A kernel `K ⊆ S` of the induced subdigraph `D[S]`: independent and out-absorbing. -/
@[expose] def IsKernel {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) (S K : Finset V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, D.arc u v = false) ∧
    ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.arc u v = true

/-- Every induced subdigraph `D[S]` admits a kernel. -/
@[expose] def IsKernelPerfect {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) : Prop :=
  ∀ S : Finset V, ∃ K : Finset V, D.IsKernel S K

end Cslib.ForMathlib.SimpleGraph.GraphOrientation

namespace Cslib.Combinatorics.Choosability

open Cslib.ForMathlib.SimpleGraph

universe u

open scoped Classical in
/-- The one-color kernel argument of Bondy–Boppana–Siegel as used in Section 2 of [Galvin1995].
If every subset of `S` has an independent, out-absorbing kernel, lists larger than the
outdegree in `S` admit a coloring that separates the endpoints of each arc in `S`.
The kernel condition on singletons rules out loops in `S`. Both arc directions may occur
between distinct vertices. The nonempty color type allows a total coloring outside `S`. -/
theorem exists_listColoring_of_kernelPerfect {V α : Type*} [Nonempty α]
    (S : Finset V) (arc : V → V → Prop)
    (hkp : ∀ T ⊆ S, ∃ K : Finset V, K ⊆ T ∧
      (∀ u ∈ K, ∀ v ∈ K, ¬ arc u v) ∧ (∀ u ∈ T, u ∉ K → ∃ v ∈ K, arc u v))
    (L : V → Finset α) (hL : ∀ v ∈ S, (S.filter (arc v)).card + 1 ≤ (L v).card) :
    ∃ c : V → α, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, arc u v → c u ≠ c v := by
  classical
  revert hkp L
  refine Finset.strongInductionOn S ?_
  intro S ih hkp L hL
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨fun _ => ‹Nonempty α›.some, by simp⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) (hL v₀ hv₀))
    obtain ⟨K, hKSa, hKind, hKabs⟩ := hkp (S.filter fun v => a ∈ L v) (Finset.filter_subset _ _)
    have hKS : K ⊆ S := hKSa.trans (Finset.filter_subset _ _)
    have hKne : K.Nonempty := if h : v₀ ∈ K then ⟨v₀, h⟩ else
      (hKabs v₀ (Finset.mem_filter.2 ⟨hv₀, ha⟩) h).imp fun _ => And.left
    obtain ⟨c', hc'm, hc'a⟩ := ih (S \ K) (Finset.sdiff_ssubset hKS hKne)
      (fun T hT => hkp T (hT.trans Finset.sdiff_subset))
      (fun v => (L v).erase a) fun v hv => by
        have ⟨hvS, hvK⟩ := Finset.mem_sdiff.1 hv
        have hsub := Finset.filter_subset_filter (arc v)
          (Finset.sdiff_subset (s := S) (t := K))
        have := hL v hvS
        by_cases hav : a ∈ L v
        · obtain ⟨w, hwK, hvw⟩ := hKabs v (Finset.mem_filter.2 ⟨hvS, hav⟩) hvK
          have := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2
            ⟨w, Finset.mem_filter.2 ⟨hKS hwK, hvw⟩, by simp [hwK]⟩)
          have := Finset.card_erase_of_mem hav
          omega
        · rw [Finset.erase_eq_of_notMem hav]
          have := Finset.card_le_card hsub
          omega
    refine ⟨fun v => if v ∈ K then a else c' v,
      fun v hv => if hvK : v ∈ K then by simpa [hvK] using (Finset.mem_filter.1 (hKSa hvK)).2
        else by simpa [hvK] using Finset.mem_of_mem_erase (hc'm v (Finset.mem_sdiff.2 ⟨hv, hvK⟩)),
      fun u hu v hv huv => ?_⟩
    dsimp only
    split_ifs with huK hvK hvK
    · exact (hKind u huK v hvK huv).elim
    · exact Ne.symm (Finset.ne_of_mem_erase (hc'm v (Finset.mem_sdiff.2 ⟨hv, hvK⟩)))
    · exact Finset.ne_of_mem_erase (hc'm u (Finset.mem_sdiff.2 ⟨hu, huK⟩))
    · exact hc'a u (Finset.mem_sdiff.2 ⟨hu, huK⟩) v (Finset.mem_sdiff.2 ⟨hv, hvK⟩) huv

/-- Specializing the one-color kernel argument of Bondy–Boppana–Siegel [Galvin1995]
to a simple graph `G`, every kernel-perfect orientation `D` of `G` witnesses
`(D.arcOutdeg + 1)`-choosability. -/
theorem isSizeChoosable_of_isKernelPerfect {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : GraphOrientation G) (hkp : D.IsKernelPerfect) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  classical
  intro L hL
  obtain ⟨c, hc_mem, hc_arc⟩ :=
    exists_listColoring_of_kernelPerfect Finset.univ (fun u v => D.arc u v = true)
      (fun T _ => by
        obtain ⟨K, hKT, hKind, hKabs⟩ := hkp T
        exact ⟨K, hKT, fun u hu v hv => by simp [hKind u hu v hv], hKabs⟩) L
      (fun v _ => by
        rw [Finset.filter_congr_decidable _ _ (fun _ => Classical.propDecidable _),
          ← GraphOrientation.arcOutdeg_eq_card_filter]
        exact hL v)
  refine ⟨c, fun v => hc_mem v (Finset.mem_univ _), fun u v huv => ?_⟩
  rcases (D.adj_iff_arc u v).1 huv with h | h
  · exact hc_arc u (Finset.mem_univ _) v (Finset.mem_univ _) h
  · exact (hc_arc v (Finset.mem_univ _) u (Finset.mem_univ _) h).symm

/-- Maximum degree of a finite bipartite edge set `E : Finset (A × B)`. -/
@[expose] def bipMaxDegree {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) : ℕ :=
  max ((Finset.univ : Finset A).sup fun a => (E.filter fun e => e.fst = a).card)
      ((Finset.univ : Finset B).sup fun b => (E.filter fun e => e.snd = b).card)

/-- A maximum degree bound on a bipartite edge set is equivalent to bounding the incidence
count at every left and right endpoint. -/
theorem bipMaxDegree_le_iff {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {d : ℕ} :
    bipMaxDegree E ≤ d ↔
      (∀ a, (E.filter fun e => e.fst = a).card ≤ d) ∧
      (∀ b, (E.filter fun e => e.snd = b).card ≤ d) := by
  simp [bipMaxDegree, max_le_iff, Finset.sup_le_iff]

/-- A finite set of bipartite endpoint pairs `E : Finset (A × B)` admits a proper edge coloring
using colors below `bipMaxDegree E`. The indexed coloring criterion uses Kőnig's alternating-path
argument [Konig1916]. -/
theorem konig_bipartite_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) :
    ∃ col : A × B → ℕ, (∀ e ∈ E, col e < bipMaxDegree E) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
  exact (bipartite_indexed_edgeColoring_iff E Prod.fst Prod.snd (bipMaxDegree E)).2
    ((bipMaxDegree_le_iff (E := E)).1 le_rfl)

end Cslib.Combinatorics.Choosability
