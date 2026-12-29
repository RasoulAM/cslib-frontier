/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Subgraph.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Basic

/-!
# Complete graph supported on a finite vertex subset

Given a finite subset `S : Finset V`, `Cslib.ForMathlib.SimpleGraph.cliqueOn S` is the spanning
simple graph on `V` whose edges are precisely all unordered pairs of distinct vertices in `S`,
defined as the spanning coercion of the induced top subgraph
`((⊤ : (⊤ : SimpleGraph V).Subgraph).induce (S : Set V)).spanningCoe`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.cliqueOn`: complete graph on a finite vertex subset `S`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.cliqueOn_adj`: adjacency characterization for `cliqueOn S`.
* `Cslib.ForMathlib.SimpleGraph.isClique_cliqueOn_of_subset`: every subset of `S` is a clique in
  `cliqueOn S`.
* `Cslib.ForMathlib.SimpleGraph.subset_of_isClique_cliqueOn`: every clique of size at least `2` in
  `cliqueOn S` is contained in `S`.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

/-- The complete graph on a finite vertex subset `S` (and no edges outside `S`). -/
abbrev cliqueOn {V : Type*} (S : Finset V) : SimpleGraph V :=
  ((⊤ : (⊤ : SimpleGraph V).Subgraph).induce (S : Set V)).spanningCoe

/-- Adjacency in `cliqueOn S` holds iff both endpoints lie in `S` and are distinct. -/
theorem cliqueOn_adj {V : Type*} {S : Finset V} {u v : V} :
    (cliqueOn S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  simp [cliqueOn]

/-- If `A ⊆ S`, then `A` is a clique in `cliqueOn S`. -/
theorem isClique_cliqueOn_of_subset {V : Type*} {S A : Finset V} (hAS : A ⊆ S) :
    (cliqueOn S).IsClique (A : Set V) :=
  fun _ hx _ hy hne => ⟨hAS hx, hAS hy, hne⟩

/-- Any clique `A` in `cliqueOn S` of size at least `2` is contained in `S`. -/
theorem subset_of_isClique_cliqueOn {V : Type*} {S A : Finset V} (hcard : 2 ≤ A.card)
    (hcl : (cliqueOn S).IsClique (A : Set V)) : A ⊆ S := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) x
  exact (hcl hx hy hyx.symm).1

end Cslib.ForMathlib.SimpleGraph
