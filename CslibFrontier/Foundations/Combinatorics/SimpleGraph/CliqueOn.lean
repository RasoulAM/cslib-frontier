/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Subgraph.lean`)

public import CslibFrontier.Init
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

end Cslib.ForMathlib.SimpleGraph
