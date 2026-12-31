/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Problems.UDistance.Completeness
import CslibFrontier.Logics.FirstOrder.Locality.Reachability

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Reachability" =>
%%%
tag := "reachability"
%%%

Can you get from `s` to `t`? Draw a triangle with corners `s`, `u` and `t`. The route through `u`
is a simple path of length two. Yet the distance from `s` to `t` is one. Erase the direct edge.
The two-edge path is still there. What changed is that it is now shortest.

That one edge separates three questions about a finite simple undirected graph. Distance counts
the edges on a shortest path. It is zero from a vertex to itself and infinite between components.

```lean -show
open Cslib.Complexity
```

* *Can I get there?* Reingold's theorem ({name}`USTCON_mem_L`) puts undirected connectivity in
  `L`. A deterministic machine needs only logarithmically many bits of working memory.
* *Can I get there in at most `K` steps?* With `K` supplied as part of the input, the problem is
  `NL`-complete ({name}`UDistanceAtMost.logSpaceComplete`). A nondeterministic machine can guess
  a route, keeping the current vertex and a step counter. It can stop after the smaller of `K`
  and the number of vertices, since deleting cycles only shortens the route.
* *Is the distance exactly `K`?* This too is `NL`-complete ({name}`UDistanceEq.logSpaceComplete`).
  Check that there is a route within budget and rule out every shorter one. The second test uses
  closure of `NL` under complement ({name}`UDistanceEq.mem_NL`). This is the shortest-distance
  interpretation of Goldreich's January 2007 draft, Exercise 5.24. The triangle shows why the
  distinction matters.

For original sources, exact hypotheses and review notes, compare the records for
[connectivity][ustcon], [distance at most `K`][at-most] and
[shortest distance exactly `K`][exact]. The last record explains why the wording matters.

These results concern valid inputs. The graph encoding {name}`encUSTCON` gives the number of
vertices and the two terminals in unary, followed by the adjacency matrix. The distance problems
use {name}`encUDistance`, which frames that encoding and appends `K` in binary. Fixing `K` in
advance changes the problem. For any one fixed limit we could enumerate all candidate routes
using a constant number of vertex counters.

*How can a distance limit recover direction?*

`NL` is the nondeterministic counterpart of `L`. Completeness means that the problem belongs to
`NL` and that every problem in `NL` reduces to it by a deterministic logspace many-one reduction.
The trick is to encode a _directed_ reachability question in an _undirected_ graph.

Take a directed graph on `n` vertices. Make a copy of every vertex in each layer from `0` to `n`.
For an arc from `v` to `w`, join `v` in one layer to `w` in the next by an undirected edge.
Also join each vertex to its own next copy, so we can wait. Ask whether we can get from `s`
in layer `0` to `t` in layer `n` in at most `n` steps.

Every step must climb a layer. Going back even once would cost two extra steps. So each move
follows an original arc or waits. Conversely, a directed path can be shortened to a simple path
and padded with waits. The construction itself uses logarithmic working space
({name}`STCONInstance.computableInLogSpace_distanceInstance`).

Here is the payoff. The two distance tests disagreed on the triangle with `K = 2`. On _every_
output of this construction they agree. Each is equivalent to the original directed question.
The proof goes through that common question, reversing the second equivalence.

```
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Problems.UDistance.Completeness

open Cslib.Complexity
```

```lean
example (J : STCONInstance) :
    J.distanceInstance ∈ UDistanceAtMost ↔ J.distanceInstance ∈ UDistanceEq :=
  J.distanceInstance_mem_UDistanceAtMost_iff.trans
    J.distanceInstance_mem_UDistanceEq_iff.symm
```

*Does this separate `L` and `NL`?* No. Whether they coincide is open. If the bounded problem had a
deterministic logspace algorithm, we could use it after the reduction to solve any `NL` problem
in `L`. The hypothesis `h` below is the assumption that such an algorithm exists.

```lean
example {α : Type} (enc : α ↪ List Bool)
    (h : UDistanceAtMost ∈ L encUDistance) : L enc = NL enc :=
  Set.Subset.antisymm L_subset_NL
    (UDistanceAtMost.logSpaceHard.subset_L h enc)
```

Which direction is missing? The class atlas links to the [proof of `L ⊆ NL`][forward].
Reverse the inclusion to see the [open question][reverse]. To explore what else contains
each class, select it in the class list. Compare the
[Complexity Zoo entry for `L`][zoo-l] with [its entry for `NL`][zoo-nl].

For why the reduction and the algorithm can share logarithmic space, see
{ref "space-complexity"}[Space Complexity].

*Can one formula express reachability?*

Give a first-order formula only equality and adjacency. For any fixed distance limit we can
write down a formula by naming intermediate vertices, allowing a step to stay put. There is a
clever way to double the limit with just one more level of nested quantifiers. Ask whether
there exists a midpoint within the old limit of both endpoints. Starting with “equal or
adjacent”, `k` rounds give distance at most `2 ^ k`
({name}`Cslib.Logic.FO.Locality.realize_distLE`) at quantifier rank `k`
({name}`Cslib.Logic.FO.Locality.quantifierRank_distLE`).

But a single fixed formula cannot test reachability on all finite simple graphs
({name}`Cslib.Logic.FO.Locality.not_exists_formula_reachable`). Picture two disjoint copies of a
long path. Compare the endpoints of one copy with the left endpoint of one and the right
endpoint of the other. The nearby vertices look the same, yet only the first pair is connected.
For a formula of rank `q` to work on this graph, each path can have at most `3 ^ (q + 1) + 1`
vertices ({name}`Cslib.Logic.FO.Locality.card_le_of_realize_iff_reachable_pathGraph`).

Reingold's machine can use more memory as the input grows. The formula has to keep the same
quantifier rank. To see what changes when the language itself gains a transitive closure
operator, continue to {ref "operator-tc"}[Tuple Reachability].

What if the vertices come in order? The [atlas comparison of `FO` and `FO(TC)`][fo-tc]
allows order, numeric constants and bit tests on structures with at least two elements.
The [proof that the inclusion is strict][tc-fo] uses a different question. Is the number
of marked positions even? With deterministic transitive closure we can follow a scan
from left to right, flipping one bit at each mark. No single first-order sentence can
answer that question on all these inputs, even with the extra operations.

[ustcon]: ../viz/results.html#r=reingold
[at-most]: ../viz/results.html#r=undirected-distance-at-most-nl-complete
[exact]: ../viz/results.html#r=undirected-shortest-distance-nl-complete
[forward]: ../class-inclusions/#tab=uniform&cell=L%3ANL
[reverse]: ../class-inclusions/#tab=uniform&cell=NL%3AL
[fo-tc]: ../class-inclusions/#tab=descriptive&cell=FO%3AFO%28TC%29
[tc-fo]: ../class-inclusions/#tab=descriptive&cell=FO%28TC%29%3AFO
[zoo-l]: https://complexityzoo.net/Complexity_Zoo:L#l
[zoo-nl]: https://complexityzoo.net/Complexity_Zoo:N#nl
