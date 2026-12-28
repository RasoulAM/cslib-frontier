/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndexedEdgeColoring

/-!
# Kernel-Perfect Orientations and Kőnig's Bipartite Edge-Coloring Theorem

Purely combinatorial formalization (zero `Real` dependency) of digraph kernels, the
Bondy–Boppana–Siegel kernel-perfect list-coloring lemma `[Galvin1995]`, and Kőnig's line-coloring
theorem `[Konig1916]` on finite bipartite edge sets via Kempe-chain color swaps.
This module re-exports the indexed coloring criterion, which allows parallel edges.

## Main definitions

* `Cslib.Combinatorics.Choosability.GraphOrientation.IsKernel`, `IsKernelPerfect`: digraph kernels
  and kernel-perfect orientations.
* `Cslib.Combinatorics.Choosability.bipMaxDegree`: maximum degree of a finite bipartite edge set.

## Main results

* `Cslib.Combinatorics.Choosability.isSizeChoosable_of_isKernelPerfect`: Bondy–Boppana–Siegel
  kernel-perfect list-coloring lemma.
* `Cslib.Combinatorics.Choosability.bipartite_indexed_edgeColoring_iff`: the endpoint degree
  criterion for coloring indexed bipartite edges.
* `Cslib.Combinatorics.Choosability.konig_bipartite_edgeColoring`: Kőnig's line-coloring theorem.

## References

* [Galvin1995]
* [Konig1916]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

universe u

/-- A kernel `K ⊆ S` of the induced subdigraph `D[S]`: independent and out-absorbing. -/
@[expose] def GraphOrientation.IsKernel {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) (S K : Finset V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, D.arc u v = false) ∧
    ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.arc u v = true

/-- Every induced subdigraph `D[S]` admits a kernel. -/
@[expose] def GraphOrientation.IsKernelPerfect {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) : Prop :=
  ∀ S : Finset V, ∃ K : Finset V, D.IsKernel S K

/-- Bondy–Boppana–Siegel kernel-perfect list-coloring lemma (`[Galvin1995]`): every
kernel-perfect orientation `D` of `G` witnesses `(D.arcOutdeg + 1)`-choosability. -/
theorem isSizeChoosable_of_isKernelPerfect {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : GraphOrientation G) (hkp : D.IsKernelPerfect) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  classical
  suffices ∀ S : Finset V, ∀ L : V → Finset ℕ,
      (∀ v ∈ S, (S.filter fun w => D.arc v w = true).card + 1 ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v from
    fun L hL => by
      simpa [IsProperListColoring, GraphOrientation.arcOutdeg] using
        this Finset.univ L (by simpa [GraphOrientation.arcOutdeg] using hL)
  refine Finset.strongInduction fun S ih L hL => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) (hL v₀ hv₀))
    obtain ⟨K, hKSa, hKind, hKabs⟩ := hkp (S.filter fun v => a ∈ L v)
    have hKS : K ⊆ S := hKSa.trans (Finset.filter_subset _ _)
    have hKne : K.Nonempty := if h : v₀ ∈ K then ⟨v₀, h⟩ else
      (hKabs v₀ (Finset.mem_filter.2 ⟨hv₀, ha⟩) h).imp fun _ => And.left
    obtain ⟨c', hc'm, hc'a⟩ := ih (S \ K) (Finset.sdiff_ssubset hKS hKne)
      (fun v => (L v).erase a) fun v hv => by
        have ⟨hvS, hvK⟩ := Finset.mem_sdiff.1 hv
        have hsub := Finset.filter_subset_filter (D.arc v · = true)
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
    · rcases (D.adj_iff_arc u v).1 huv with h | h <;> grind
    · exact Ne.symm (Finset.ne_of_mem_erase (hc'm v (Finset.mem_sdiff.2 ⟨hv, hvK⟩)))
    · exact Finset.ne_of_mem_erase (hc'm u (Finset.mem_sdiff.2 ⟨hu, huK⟩))
    · exact hc'a u (Finset.mem_sdiff.2 ⟨hu, huK⟩) v (Finset.mem_sdiff.2 ⟨hv, hvK⟩) huv

/-- Maximum degree of a finite bipartite edge set `E : Finset (A × B)`. -/
@[expose] def bipMaxDegree {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) : ℕ :=
  max ((Finset.univ : Finset A).sup fun a => (E.filter fun e => e.fst = a).card)
      ((Finset.univ : Finset B).sup fun b => (E.filter fun e => e.snd = b).card)

/-- Kőnig's line-coloring theorem (`[Konig1916]`) on a finite bipartite edge set `E`. -/
theorem konig_bipartite_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) :
    ∃ col : A × B → ℕ, (∀ e ∈ E, col e < bipMaxDegree E) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
  exact (bipartite_indexed_edgeColoring_iff E Prod.fst Prod.snd (bipMaxDegree E)).2
    ⟨fun a => (Finset.le_sup (f := fun a => (E.filter fun e => e.fst = a).card)
      (Finset.mem_univ a)).trans (le_max_left _ _),
    fun b => (Finset.le_sup (f := fun b => (E.filter fun e => e.snd = b).card)
      (Finset.mem_univ b)).trans (le_max_right _ _)⟩

end Cslib.Combinatorics.Choosability
