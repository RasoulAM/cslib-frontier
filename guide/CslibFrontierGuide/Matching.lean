/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
import VersoManual
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Endpoint
import CslibFrontier.Computability.Complexity.Problems.VertexCover.Approximation
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Crown
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiKonig

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Unweighted Graph Matching" =>
%%%
tag := "unweighted-graph-matching"
%%%

Import the endpoint below for executable perfect search, maximum search, and ordinary native
polynomial-time certificates. The mathematical model is the existing Mathlib subgraph of
{name}`Cslib.Complexity.Graph.induced`.

Can a bigger matching give you a worse cover? Try the two edge orders in
{ref "matching-vertex-cover"}[Matching and vertex cover].

```
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Endpoint

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching)
```

```lean -show
open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching)
```

# Search and interpret the result

A {name}`Cslib.Complexity.Graph` stores declared natural-number names in
{name}`Cslib.Complexity.Graph.vertices` and original endpoint pairs in
{name}`Cslib.Complexity.Graph.edges`. Names are binary, even when numerically large. The matching
interpretation is undirected: it discards loops and undeclared endpoints, and deduplicates
parallel or reversed edges and repeated declarations. Selected pairs retain their original
orientation; the input record retains its original lists.

```lean
def oneEdge : Graph := ⟨[7, 42, 7], [(7, 7), (42, 7), (7, 42)]⟩

example : oneEdge.maximumMatching = [(42, 7)] := by decide +kernel

example : oneEdge.perfectMatching = some [(42, 7)] := by decide +kernel

example : oneEdge.decidePerfectMatching = true := by decide +kernel
```

{name}`Cslib.Complexity.Graph.maximumMatching` always returns a maximum matching, including
when the graph has isolates or an odd cycle. {name}`Cslib.Complexity.Graph.perfectMatching`
returns `none` when some declared vertex cannot be covered. On the empty graph it returns
`some []`.

The output has an associated subgraph in the original mathematical model. Its edges are
exactly the returned pairs in either orientation:

```lean
example (G : Graph) : IsMaximumMatching G.maximumMatchingSubgraph :=
  maximumMatchingSubgraph_isMaximumMatching G

example (G : Graph) (M : G.induced.Subgraph) (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ G.maximumMatching.length :=
  maximumMatching_cardinality G M hM

example (G : Graph) {edges : List (ℕ × ℕ)}
    (h : G.perfectMatching = some edges) :
    edges = G.maximumMatching ∧ G.maximumMatchingSubgraph.IsPerfectMatching :=
  perfectMatching_spec h

example (G : Graph) : G.decidePerfectMatching = true ↔
    ∃ M : G.induced.Subgraph, M.IsPerfectMatching :=
  decidePerfectMatching_eq_true G
```

For clients storing edge positions, {name}`Cslib.Complexity.Graph.maximumMatchingPositions`
returns positions in the normalized edge list, and
{name}`Cslib.Complexity.Graph.edgesAtPositions` converts them to original pairs executably.

# Use the resource certificates

The input encoding {name}`Cslib.Complexity.encGraph` charges both complete framed lists,
including binary names. The output encoding {name}`Cslib.Complexity.Graph.encMatching` is a
framed list of binary endpoint pairs. No model, degree bound, perfect solver, or runtime witness
is supplied by the caller.

```lean
example : ComputableInPolyTime maximumMatching encGraph encMatching :=
  computableInPolyTime_maximumMatching

example : ComputableInPolyTime perfectMatching encGraph
    (encSilentOption encMatching) :=
  computableInPolyTime_perfectMatching

example : perfectMatchingProblem ∈ P encGraph := perfectMatchingProblem_mem_P
```

The implementation specializes the Kazda–Kolmogorov–Rolinek even-delta-matroid solver. Each
vertex chooses an incident edge or a private unmatched port, whose other end is pinned false.
Mutually true original edges form a matching; the exact defect identity makes minimum defect
equivalent to maximum cardinality. All generated table rows, their widths, retained name bits,
intermediate solver states and output bits enter polynomial composition. Loops enumerate only
actual lists, including for sparse binary names. These certificates do not assert a tight
classical Edmonds operation bound or solve weighted/min-cost matching. Typed encoded inputs
also do not by themselves provide a parser for malformed bit strings.

# When does a matching tell you the minimum vertex cover?
%%%
tag := "matching-vertex-cover"
%%%

A *matching* is a set of edges that share no vertices. A *vertex cover* is a set of vertices
that meets every edge. Count the edges in any matching. You have a lower bound on the number
of vertices in any cover, since each matched edge needs a different vertex. On a bipartite
graph a *maximum* matching gives the exact answer. Which vertices should you take?

Try the path `0 — 1 — 2 — 3`. Its two outer edges force you to take at least two vertices.
The middle pair `1, 2` covers all three edges. So the minimum is two. Now scan the edges,
keep an edge whenever both ends are still free, and return both ends of every kept edge.

* Start at an end. Keep `0 — 1`, skip `1 — 2`, keep `2 — 3`. The matching is as large as
  possible. The cover contains all four vertices, twice the minimum.
* Start in the middle. Both outer edges touch the first choice. The matching has only one
  edge, but the cover is optimal.

The second matching is *maximal*: no edge can be added. To make it bigger you have to undo
a choice. The first is *maximum*: no matching is bigger. Improving the matching can make
the endpoint cover worse.

Here are both orders from the
[vertex cover tests](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/VertexCover.lean).
These imports and namespaces let you try the examples on their own.

```
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Endpoint
import CslibFrontier.Computability.Complexity.Problems.VertexCover.Approximation
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GallaiMilgramGallaiRoyRobbinsAndKonig.GallaiKonig

open Cslib.Complexity Cslib.Complexity.Graph
open Cslib.Combinatorics.GallaiMilgramRobbins
```

```lean
open Cslib.Complexity.VertexCover Cslib.Algorithms.Lean.VertexCover

def path4 : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3)]⟩

def path4Mid : Graph :=
  ⟨[0, 1, 2, 3], [(1, 2), (0, 1), (2, 3)]⟩

example : greedyMatching path4.edges = [(0, 1), (2, 3)] ∧
    approxCover path4 = [0, 1, 2, 3] ∧
    greedyMatching path4Mid.edges = [(1, 2)] ∧
    approxCover path4Mid = [1, 2] := by decide +kernel
```

*Why does a factor of two always suffice?* If an edge had neither endpoint in the cover,
we could still add it to the matching. Maximality rules this out. Each edge we kept costs
us two vertices and costs any optimum at least one. This is the argument of Cormen,
Leiserson, Rivest and Stein, [Introduction to Algorithms](https://mitpress.mit.edu/9780262033848/introduction-to-algorithms/),
third edition, §35.1, Theorem 35.1.

The Lean proofs separate feasibility ({name}`approxCover_mem_VertexCover`), the size bound
({name}`length_approxCover_le_two_mul_vertexCoverNum`) and polynomial time
({name}`computableInPolyTime_approxCover`). The last measures time on a multitape Turing
machine in the bit length of {name}`encGraph`, including both lists and binary vertex names.
The output is a framed list of binary names. The scan ignores loops and edges with an
undeclared endpoint. Repeated or reversed copies cannot make it take a vertex twice.

We can even use the guarantee backwards. Returning four forces the minimum to be at least
two. Returning two proves that two suffice. The key step is checking that reordering the
edges leaves adjacency unchanged, so both bounds apply to the same graph.

```lean
example : path4.vertexCoverNum = 2 ∧ path4Mid.vertexCoverNum = 2 := by
  have same : path4.toSimpleGraph = path4Mid.toSimpleGraph := by
    ext u v
    simp only [Graph.toSimpleGraph_adj, path4, path4Mid, List.mem_cons]
    tauto
  have eq : path4.vertexCoverNum = path4Mid.vertexCoverNum :=
    congrArg (fun H : SimpleGraph ℕ =>
      (H.induce {v | v ∈ path4.vertices}).vertexCoverNum.toNat) same
  have lo := length_approxCover_le_two_mul_vertexCoverNum path4
  have hi := vertexCoverNum_le_of_mem_VertexCover
    (approxCover_mem_VertexCover path4Mid)
  have four : (approxCover path4).length = 4 := by decide +kernel
  have two : (approxCover path4Mid).length = 2 := by decide +kernel
  omega
```

*What does bipartiteness buy?* Split the path into `0, 2` on the left and `1, 3` on the
right. Every edge crosses. On any such graph, Kőnig–Egerváry duality says the maximum
matching size equals the minimum cover size. See [Kőnig's 1931 proof](https://arxiv.org/pdf/2009.03780)
in Gábor Szárnyas's translation. Drop the restriction and try a triangle. Any two edges
meet, so a maximum matching has size one. Any single vertex misses the opposite edge,
so a minimum cover has size two.

Why does a split help? The left side meets every edge and has no internal edges.
From those two properties the library constructs a cover whose vertices can each be
paired with a distinct neighbor outside the cover
({name}`Cslib.ForMathlib.SimpleGraph.exists_isVertexCover_isMatchingInto`).
Those pairs form a matching as large as the cover. The lower bound we started with
now certifies both at once.

```lean -show
open Cslib.Combinatorics.GallaiMilgramRobbins
```

Here is a derivation for the executable matching algorithm. Both sides use
{name}`Graph.induced`, the simple graph on the distinct declared names.
{name}`length_maximumMatching` counts the returned pairs as edges of the matching subgraph.
The first conclusion of {name}`konig_egervary_bipartite_duality`
applies even with isolated vertices. The final conversion to natural numbers matches
{name}`Graph.vertexCoverNum`.

```lean
example (G : Graph) (h : G.induced.IsBipartite) :
    G.maximumMatching.length = G.vertexCoverNum := by
  have dual := konig_egervary_bipartite_duality G.induced h
    (maximumMatchingSubgraph_isMaximumMatching G)
  rw [length_maximumMatching, Graph.vertexCoverNum, ← dual.1,
    ENat.toNat_natCast]
```

This computes the optimum *size*. Taking both endpoints of a maximum matching on a
bipartite graph returns exactly twice that many vertices. Even choosing one endpoint
per edge requires care: on the path, choosing `0, 3` misses the middle edge.

For the unrestricted decision problem, see the {ref "catalogue"}[NP-completeness catalogue].
There the target means *exactly* `k` declared vertices. A smaller cover can be padded only
when there are at least `k` distinct declared names
({name}`Cslib.Complexity.mem_VertexCover_iff_vertexCoverNum_le`).
