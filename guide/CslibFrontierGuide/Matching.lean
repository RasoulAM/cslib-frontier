/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
import VersoManual
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSetGap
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
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Complexity.Problems.FeedbackVertexSetGap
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
theorem path4_optima :
    path4.vertexCoverNum = 2 ∧ path4Mid.vertexCoverNum = 2 := by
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

## Which graph restrictions change the answer?

The [Information System on Graph Classes and their Inclusions][isgci-bipartite] is built for
varying the graph class and inspecting the associated problem records. Its bipartite entry
starts from exactly the restriction used below and gives routes to narrower classes.

This chapter follows one representation route. For `G : Graph`, the hypothesis
`G.induced.IsBipartite` does not supply a chosen bipartition. The derivation below shows
that `G.maximumMatching.length` is nevertheless `G.vertexCoverNum`; it does not construct
a cover for that `Graph` value.

Elsewhere, Frontier's [explicitly bipartitioned solver][hopcroft-karp] takes a Boolean
matrix `Fin m × Fin r → Bool` and returns both a maximum matching and a minimum cover,
with checked correctness. Frontier also has other theorems about bipartite graphs. Beyond
the concrete bridge below, the missing pieces are a reusable adapter between these
representations and a general graph-class restriction index. Those are coverage and
navigation gaps, not open-problem claims.

Here is the bridge on our four-vertex path. Put even names on the left and odd
names on the right. Row 0 meets column 0; row 1 meets both columns. The checked
equivalence says this three-entry Boolean matrix has exactly the path's
left-to-right edges.

```lean
def path4Matrix (e : Fin 2 × Fin 2) : Bool :=
  decide (e.1.val = 1 ∨ (e.1.val = 0 ∧ e.2.val = 0))

def path4Left (u : Fin 2) : ℕ := 2 * u.val

def path4Right (v : Fin 2) : ℕ := 2 * v.val + 1

example : ∀ u v,
    path4Matrix (u, v) = true ↔
      path4.toSimpleGraph.Adj (path4Left u) (path4Right v) := by
  have bridge : ∀ u v,
      path4Matrix (u, v) =
        path4.adjBool (path4Left u) (path4Right v) := by
    decide +kernel
  intro u v
  rw [← Graph.adjBool_eq_true_iff, bridge]
```

The matrix is now ready for the explicitly bipartitioned solver linked above.
That solver returns vertices in the two finite index types, not the original
natural-number names: translate its left output with `path4Left` and its right
output with `path4Right`.

This is a checked example bridge, not yet a reusable adapter from an arbitrary
`G : Graph` plus a proved bipartition. The generic adapter is still missing.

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
What can the returned list tell you about a budget? Try the
{ref "vertex-cover-gap"}[factor-two gap].

# Can a factor-two approximation decide a factor-two gap?
%%%
tag := "vertex-cover-gap"
%%%

Can you tell whether one vertex suffices or at least two are needed? The list returned
by the {ref "matching-vertex-cover"}[matching scan] can be identical in both cases.
Try these two graphs on the same four vertices. Scan the edge from `1` to `2` first.

* Keep only that edge. The scan returns `[1, 2]`. Vertex `1` alone would do.
* Restore the outer edges of the path. The scan still returns `[1, 2]`. Now the two
  disjoint outer edges force every cover to have at least two vertices.

These inputs land on opposite sides of {name}`GapVertexCover` at ratio two. A *promise*
specifies the cases in which the answer matters. For budget `k` and ratio `r`, answer yes
if the minimum is at most `k`. Answer no if the minimum is at least `r * k` and
`k < r * k`. That last condition matters at budget zero. A positive minimum is
then outside the promise.

Here Lean checks the identical output and the two promise memberships. The first graph
has a one-vertex cover. For the second we reuse the path calculation.

```lean
def middleEdge : Graph := ⟨path4Mid.vertices, [(1, 2)]⟩

example :
    approxCover middleEdge = approxCover path4Mid ∧
    (⟨middleEdge, 1⟩ : VertexCoverInstance) ∈ (GapVertexCover 2).yes ∧
    (⟨path4Mid, 1⟩ : VertexCoverInstance) ∈ (GapVertexCover 2).no := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [mem_yes_GapVertexCover_iff, mem_VertexCover_iff_mk]
    refine ⟨{1}, by simp [middleEdge, path4Mid], ?_, by decide⟩
    intro u _ v _ h
    simp only [Graph.toSimpleGraph_adj, middleEdge, List.mem_singleton,
      Prod.mk.injEq, Finset.mem_singleton] at h ⊢
    tauto
  · norm_num [GapVertexCover, PromiseProblem.mem_no_gapMin, path4_optima.2]
```

*Change one inequality.* Suppose the no case requires *more than* twice the budget.
Now the length alone suffices. In the yes case the scan returns at most `2 * k`
vertices. In the no case even the best cover needs more. This test works
for any ratio strictly larger than two on promised inputs.

```lean
example (G : Graph) (k : ℕ)
    (promise : G.vertexCoverNum ≤ k ∨ 2 * k < G.vertexCoverNum) :
    (approxCover G).length ≤ 2 * k ↔ G.vertexCoverNum ≤ k := by
  have lower := vertexCoverNum_le_of_mem_VertexCover
    (approxCover_mem_VertexCover G)
  have upper := length_approxCover_le_two_mul_vertexCoverNum G
  omega
```

## Which guarantees survive a reduction?

Compare [minimum vertex cover][vc-entry] and [minimum feedback vertex set][fvs-entry]
in the *Compendium of NP Optimization Problems*, edited by Pierluigi Crescenzi and
Viggo Kann. The second problem asks for the fewest vertices whose deletion breaks
every directed cycle. How much does that change our example?

Replace each undirected edge with two opposite arcs. An uncovered edge leaves a
directed cycle of length two. Conversely, deleting a cover leaves no arcs at all.
The feasible sets of declared vertices and their sizes agree exactly. The
path now has three two-cycles. Deleting `1, 2` breaks them all. Delete only `1`
and the cycle between `2` and `3` survives.

[Karp, p. 98][karp-map] gives this construction. He credits Cornell’s Algorithms
Seminar [on p. 100][karp-credit]. In Frontier, {name}`bidirect` drops loops and
{name}`dirAdj_bidirect` requires both endpoints to be declared. The next proof
uses the correspondence for every deletion set
({name}`isDirAcyclic_deleteVerts_bidirect_iff`) and equality of the minima
({name}`Graph.feedbackVertexSetNum_bidirect`). It certifies the actual list
returned by the scan on the original graph.

```lean
example (G : Graph) :
    (∀ v ∈ (approxCover G).toFinset, v ∈ (bidirect G).vertices) ∧
    ((bidirect G).deleteVerts (approxCover G).toFinset).IsDirAcyclic ∧
    (approxCover G).toFinset.card ≤ 2 * (bidirect G).feedbackVertexSetNum := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact mem_vertices_of_mem_approxCover (G := G) (List.mem_toFinset.mp hv)
  · apply isDirAcyclic_deleteVerts_bidirect_iff.mpr
    intro u hu v hv huv
    exact (isCover_approxCover G u hu v hv huv).imp
      List.mem_toFinset.mpr List.mem_toFinset.mpr
  · rw [Graph.feedbackVertexSetNum_bidirect,
      List.toFinset_card_of_nodup (nodup_approxCover G)]
    exact length_approxCover_le_two_mul_vertexCoverNum G
```

This gives a factor of two on graphs produced this way. Forgetting directions
on an arbitrary digraph can fail even on a single arc between distinct vertices.
The arc needs no deletion, while the undirected edge needs a cover of size one.

We can also read the proof backwards. A solver with a fixed approximation factor
for directed feedback vertex set gives the same factor for vertex cover.
Build the two-way arcs in polynomial time ({name}`computableInPolyTime_bidirect`),
run that algorithm and return its vertices unchanged. Both the solution cost
and the minimum stay the same.

*Which budget travels with the graph?* For the gap problem the polynomial-time map
({name}`computableInPolyTime_toGapFeedbackVertexSet`) keeps `k` and preserves both
promise sides at every ratio ({name}`mapsTo_toGapFeedbackVertexSet`). For example,
the two graphs above still give opposite answers after the transformation.

Try a budget of five on our four vertices. An at-most-five cover exists. The vertex cover
{ref "catalogue"}[decision problem] in Frontier asks for *exactly* five distinct
declared vertices, which is impossible. For such oversized targets the decision
map {name}`toFeedbackVertexSet` instead outputs a self-loop with budget zero.
It takes one deletion to break that cycle.

[vc-entry]: https://www.csc.kth.se/tcs/compendium/node10.html
[fvs-entry]: https://www.csc.kth.se/tcs/compendium/node19.html
[karp-map]: https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf#page=18
[karp-credit]: https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf#page=20
[isgci-bipartite]: https://www.graphclasses.org/classes/gc_69.html
[hopcroft-karp]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Algorithms/Lean/MaxFlow/HopcroftKarp.lean
