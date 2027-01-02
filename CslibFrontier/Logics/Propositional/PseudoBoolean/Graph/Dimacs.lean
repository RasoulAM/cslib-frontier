/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import CslibFrontier.Logics.Propositional.CNF.Dimacs
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Text

/-! # Reading DIMACS graphs

The DIMACS graph format of the Second DIMACS Implementation Challenge, as read by the graph front
ends of CakePB [Gocht, McCreesh, Myreen, Nordström, Oertel and
Tan][GochtMcCreeshMyreenNordstromOertelTan2024] (`parse_dimacs` in `graph_basicScript.sml`,
CakeML commit `14856fcf`, `examples/pseudo_bool/graph_encoding/`): a header `p edge n m` (or
`p col n m`) giving the number of vertices `n` and the number of edges `m`, then `m` lines `e u v`,
one per edge, with `1 ≤ u, v ≤ n`. Lines whose first word starts with `c` are comments, and empty
lines are skipped.

`Cslib.Logic.PL.VeriPB.Graph.parseDIMACSGraph` reads the vertex `u` of the file as the vertex
`u - 1` of `Fin n`, as CakePB numbers it from `0`. It fails on a missing or malformed header, on a
number of edge lines other than `m`, and on any other line that is not an edge line with both ends
in `1, …, n`: that is CakePB's well-formedness check (`parse_dimacs_edge`), tightened with the
header edge-count check (matching `Cslib.Logic.PL.CNF.ofDIMACS`). The edges are read as elements of
`Fin n × Fin n`, so that a parsed graph is well formed by its type: CakePB's
`parse_dimacs_good_graph` (the graph is undirected and mentions only vertices below `n`) holds by
construction, and the graph `Cslib.Logic.PL.VeriPB.Graph.DimacsGraph.graph` is a
`SimpleGraph (Fin n)` with decidable adjacency. As in CakePB, an edge may be listed in either
direction or both, and repeated edges are allowed; unlike CakePB, the declared edge count `m` of the
header is enforced, rejecting truncated files and files with extra edge lines. A loop `e u u` is
accepted and dropped, since a simple graph has none; it changes no clique.

The reader accepts some files that `parse_dimacs` rejects, and reads them as CakePB reads the same
file once the difference is removed:
* blank lines are skipped, where CakePB keeps them and fails on them;
* a line whose first word starts with `c` is a comment, where CakePB requires the word `c` itself
  (`nocomment_line`);
* the numbers may contain the digit separator `_` of `Cslib.Logic.PL.Dimacs.natOfChars?`, where
  CakePB reads them with `fromNatString`.

The words and numbers of a line are
read by the DIMACS CNF reader's `Cslib.Logic.PL.Dimacs.words` and
`Cslib.Logic.PL.Dimacs.natOfChars?`, and its lines split by the OPB lexer's
`Cslib.Logic.PL.VeriPB.Text.splitChars`.

The reader is defined on lists of characters by structural recursion, so the kernel evaluates it.
It is trusted to read a file as intended: no theorem relates the text to the graph read. Its body
is exposed so clients can evaluate it in the kernel with an ordinary import.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Graph.DimacsGraph`, `Cslib.Logic.PL.VeriPB.Graph.DimacsGraph.graph`: a
  graph read from DIMACS, and its simple graph.
* `Cslib.Logic.PL.VeriPB.Graph.parseDIMACSGraph`: the reader.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Graph

open Cslib.Logic.PL.Dimacs

/-- **A graph read from DIMACS**: its number of vertices `n`, the vertices being `Fin n`, and its
edges in the order of the file, each as the pair of its ends. -/
structure DimacsGraph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The edges. -/
  edges : List (Fin n × Fin n)
  deriving @[expose] DecidableEq, Repr

namespace DimacsGraph

/-- **The simple graph of a DIMACS graph**: `u` and `v` are adjacent when `u ≠ v` and the edge
`(u, v)` or `(v, u)` is listed. -/
@[expose] def graph (g : DimacsGraph) : SimpleGraph (Fin g.n) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ g.edges

instance (g : DimacsGraph) : DecidableRel g.graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v => (u, v) ∈ g.edges).Adj)

@[simp] theorem graph_adj {g : DimacsGraph} {u v : Fin g.n} :
    g.graph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ g.edges ∨ (v, u) ∈ g.edges) :=
  SimpleGraph.fromRel_adj _ u v

end DimacsGraph

/-- **Reading a DIMACS graph**: the header `p edge n m` or `p col n m` as the first line that is
neither empty nor a comment, then `m` edge lines `e u v` with `1 ≤ u, v ≤ n`, the vertex `u` read
as `u - 1`. Fails on a missing or malformed header, on an edge count other than `m`, and on any
other line. -/
@[expose] def parseDIMACSGraph (s : String) : Option DimacsGraph :=
  let vertex? (n : ℕ) (w : List Char) : Option (Fin n) :=
    (natOfChars? w).bind fun u => if h : 0 < u ∧ u ≤ n then some ⟨u - 1, by omega⟩ else none
  let edge? (n : ℕ) : List (List Char) → Option (Fin n × Fin n)
    | [['e'], u, v] => (vertex? n u).bind fun u => (vertex? n v).map fun v => (u, v)
    | _ => none
  let header? : List (List Char) → Option (ℕ × ℕ)
    | [['p'], lab, v, e] =>
      if lab = ['e', 'd', 'g', 'e'] ∨ lab = ['c', 'o', 'l'] then
        (natOfChars? v).bind fun v => (natOfChars? e).map fun e => (v, e)
      else none
    | _ => none
  let isRead : List (List Char) → Bool
    | [] => false
    | w :: _ => w.head? != some 'c'
  match ((Text.splitChars (· == '\n') s.toList).map (words · [])).filter isRead with
  | [] => none
  | h :: ls =>
    (header? h).bind fun (n, m) =>
      if ls.length = m then (ls.mapM (edge? n)).map fun es => ⟨n, es⟩ else none

end Cslib.Logic.PL.VeriPB.Graph
