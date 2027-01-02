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

/-! # Reading LAD graphs

The LAD graph format of the subgraph isomorphism benchmarks, as read by the subgraph isomorphism
front end of CakePB [Gocht, McCreesh, Myreen, Nordström, Oertel and
Tan][GochtMcCreeshMyreenNordstromOertelTan2024] (`parse_lad` and `check_good_graph` in
`graph_basicScript.sml`, CakeML commit `14856fcf`, `examples/pseudo_bool/graph_encoding/`): a
first line holding the number of vertices `n`, then one line per vertex `u = 0, 1, …`, holding
the number `d` of neighbours of `u` followed by the `d` neighbours. The vertices are numbered from
`0`.

`Cslib.Logic.PL.VeriPB.Graph.parseLAD` accepts a text when CakePB does, except for loops and
duplicate neighbours in an adjacency list, and on an accepted loop-free duplicate-free text it
gives the same adjacency relation as CakePB. CakePB stores each list as a set (`list_to_num_set`
in `parse_lad_edges`) and its encoder reads the neighbours sorted, while the reader here keeps each
list in the order written and requires every adjacency list to have no duplicates
(`Cslib.Logic.PL.VeriPB.Graph.nodup_nbrs_of_parseLAD`). As in CakePB:
* the words of a line are separated by spaces, tabs and carriage returns, and are decimal numerals
  (leading zeros allowed);
* a line holding no word is rejected, but the text may end with a newline;
* the count `d` must be the number of neighbours that follow, and the neighbours listed for each
  vertex must be pairwise distinct (`List.Nodup`);
* there may be fewer than `n` vertex lines, a vertex without one having no neighbours, but not
  more;
* every neighbour is below `n`, and the lists are symmetric: `v` is listed for `u` exactly when `u`
  is listed for `v` (CakePB's `check_good_graph`, its "undirectedness check").

CakePB also accepts a loop (a vertex listed among its own neighbours, which a subgraph isomorphism
must then map to a loop) and repeated neighbours in a vertex's list. A simple graph has neither
loops nor parallel edges, so the reader rejects both.

With these checks the simple graph `Cslib.Logic.PL.VeriPB.Graph.LADGraph.graph` of a graph read
has exactly the edges listed (`Cslib.Logic.PL.VeriPB.Graph.adj_iff_of_parseLAD`): nothing is
symmetrized or dropped. The words of a line are read by the DIMACS CNF reader's
`Cslib.Logic.PL.Dimacs.words`, its lines split by the OPB lexer's
`Cslib.Logic.PL.VeriPB.Text.splitChars`, and its numbers by `Nat.ofDecimal?`.

The reader is defined on lists of characters by structural recursion, so the kernel evaluates it.
It is trusted to read a file as intended: no theorem relates the text to the lists read. Its body
is exposed so clients can evaluate it in the kernel with an ordinary import.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Graph.LADGraph`, `Cslib.Logic.PL.VeriPB.Graph.LADGraph.graph`: a graph
  read from LAD, and its simple graph.
* `Cslib.Logic.PL.VeriPB.Graph.parseLAD`: the reader.

## Main statements

* `Cslib.Logic.PL.VeriPB.Graph.adj_iff_of_parseLAD`: the simple graph of a graph read has exactly
  the edges listed.
* `Cslib.Logic.PL.VeriPB.Graph.nodup_nbrs_of_parseLAD`: each neighbour list of a graph read has no
  duplicates.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Graph

open Cslib.Logic.PL.Dimacs

/-- **A graph read from LAD**: its number of vertices `n`, the vertices being `Fin n`, and the
neighbour lists of the vertices `0, 1, …` in the order of the file, a vertex beyond the end of the
list having no neighbours. -/
structure LADGraph where
  /-- The number of vertices. -/
  n : ℕ
  /-- The neighbour lists. -/
  nbrs : List (List (Fin n))
  deriving @[expose] DecidableEq, Repr

namespace LADGraph

/-- **The simple graph of a LAD graph**: `u` and `v` are adjacent when `u ≠ v` and `v` is listed
for `u` or `u` for `v`. -/
@[expose] def graph (g : LADGraph) : SimpleGraph (Fin g.n) :=
  SimpleGraph.fromRel fun u v => v ∈ g.nbrs.getD u.val []

instance (g : LADGraph) : DecidableRel g.graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun u v => v ∈ g.nbrs.getD u.val []).Adj)

@[simp] theorem graph_adj {g : LADGraph} {u v : Fin g.n} :
    g.graph.Adj u v ↔ u ≠ v ∧ (v ∈ g.nbrs.getD u.val [] ∨ u ∈ g.nbrs.getD v.val []) :=
  SimpleGraph.fromRel_adj _ u v

end LADGraph

/-- **Reading a LAD graph**: the number of vertices `n` alone on the first line, then the vertex
lines `d v₁ … v_d` of the vertices `0, 1, …`, at most `n` of them, with every `vᵢ < n`. Fails on a
malformed or empty line, on a loop, on duplicate neighbours in an adjacency list, and on neighbour
lists that are not symmetric. -/
@[expose] def parseLAD (s : String) : Option LADGraph :=
  let vertex? (n : ℕ) (w : List Char) : Option (Fin n) :=
    (Nat.ofDecimal? w).bind fun v => if h : v < n then some ⟨v, h⟩ else none
  let vertexLine? (n : ℕ) : List (List Char) → Option (List (Fin n))
    | [] => none
    | d :: ws =>
      (Nat.ofDecimal? d).bind fun d => if ws.length = d then ws.mapM (vertex? n) else none
  let isGood (n : ℕ) (ls : List (List (Fin n))) : Bool :=
    decide (ls.length ≤ n) && (List.finRange n).all fun u =>
      let adj := ls.getD u.val []
      decide adj.Nodup && adj.all fun v => u != v && (ls.getD v.val []).contains u
  let ls := Text.splitChars (· == '\n') s.toList
  let ladLines := if ls.getLast? = some [] then ls.dropLast else ls
  match ladLines.map (words · []) with
  | [h] :: ls =>
    (Nat.ofDecimal? h).bind fun n =>
      (ls.mapM (vertexLine? n)).bind fun nb => if isGood n nb then some ⟨n, nb⟩ else none
  | _ => none

/-- Unpack the simple-graph validity checks enforced by `parseLAD`. -/
private theorem parseLAD_spec {s : String} {g : LADGraph} (h : parseLAD s = some g) :
    ∀ u : Fin g.n, (g.nbrs.getD u.val []).Nodup ∧
      ∀ v ∈ g.nbrs.getD u.val [], u ≠ v ∧ u ∈ g.nbrs.getD v.val [] := by
  unfold parseLAD at h
  dsimp only at h
  split at h
  · obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨nb, -, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h with hg
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      forall_const, bne_iff_ne, ne_eq, List.contains_iff_mem] at hg
    exact hg.2
  · cases h

/-- **The graph read has exactly the edges listed**: in the simple graph of a graph read from LAD,
`u` and `v` are adjacent exactly when `v` is listed for `u` (CakePB's `check_good_graph`). -/
theorem adj_iff_of_parseLAD {s : String} {g : LADGraph} (h : parseLAD s = some g)
    (u v : Fin g.n) : g.graph.Adj u v ↔ v ∈ g.nbrs.getD u.val [] := by
  have hg := parseLAD_spec h
  rw [LADGraph.graph_adj]
  constructor
  · rintro ⟨-, hv | hu⟩
    · exact hv
    · exact ((hg v).2 u hu).2
  · intro hv
    exact ⟨((hg u).2 v hv).1, .inl hv⟩

/-- **Each neighbour list of a graph read from LAD has no duplicates**: every adjacency list
accepted by `Cslib.Logic.PL.VeriPB.Graph.parseLAD` satisfies `List.Nodup`. -/
theorem nodup_nbrs_of_parseLAD {s : String} {g : LADGraph} (h : parseLAD s = some g)
    (u : Fin g.n) : (g.nbrs.getD u.val []).Nodup :=
  (parseLAD_spec h u).1

end Cslib.Logic.PL.VeriPB.Graph
