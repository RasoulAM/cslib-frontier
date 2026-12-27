/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Multigraph.CircularLists

/-!
# Merging circular adjacency lists along a forest (Chong, Han and Lam)
-/

register_result "chong-han-lam-list-merging" where
  title := "Circular adjacency lists are merged along a forest when every edge of the \
    forest and its mate exchange their successors"
  topic := "graph algorithms"
  sources := [
    { paper := ChongHanLam2001,
      theorem := "Merging of adjacency lists: two lists that hold the two copies of an \
        edge between their vertices become one list when the two copies swap successors, \
        and doing so for all edges of a tree yields a single list for the tree",
      locator := "Journal of the ACM 48(2): the mate of an edge in §2 on p. 300, the \
        merging of §3.3 on p. 304, and Figure 3 on p. 305" }
  ]
  theorems := [
    Cslib.Multigraph.IsListing.mul_swap,
    Cslib.Multigraph.IsListing.mul
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-27 at commit 85933374af by a Claude agent that did not write \
    the code, in a separate context (agent review, not human review), against ChongHanLam2001, \
    Journal of the ACM 48(2), pp. 300, 304, 305 and 323 (https://doi.org/10.1145/375827.375847; \
    PDF of the journal article, 27 pages, SHA-256 69d3e5fe, statements read from page images \
    and from the extracted text), and the Lean declarations IsListing, the two registered \
    theorems with their private lemmas, Joins, IsAcyclic and the statement of \
    sameCycle_mul_swap_iff_of_not_sameCycle. The 6-point record is \
    https://github.com/cslib-community/cslib-frontier/pull/23261#issuecomment-8119680472. \
    Not checked: Tarjan and Vishkin [1985], the proofs step by step, the build, and the \
    other files of the change. Confirmed faithful with the deviations stated in scope."
  scope := "The paper states the merge by an example, without proof, and credits the \
    technique to Tarjan and Vishkin [1985] (p. 304). Lists as cycles of a permutation: \
    no pointers, no machine and no time, so the paper's O(1) time is not covered. The \
    entries are a type δ, pt d is the vertex at which the entry d is stored, D is the \
    set of stored entries, and the permutation next gives every entry its successor. \
    IsListing ends G pt D next: D is closed under next, and two stored entries are in \
    one cycle of next exactly when the edges G join their vertices. The paper's \
    adjacency lists of the single vertices are the case G = ∅, and its combined \
    adjacency list for a tree T is the conclusion for the edge set T. mul_swap (Figure \
    3): if G does not join the vertices of two stored entries a and b, the list of a \
    is finite, and e is an edge between these vertices, then next * swap a b, which \
    exchanges the successors of a and b, lists insert e G. mul: finitely many entries \
    are stored; θ is a permutation of the entries; every entry d that it moves is \
    stored and belongs to an edge of T (edge d), and θ d is at the other end of that \
    edge; two moved entries of one edge are each other's images; every edge of T has a \
    moved entry; and no edge of T closes a circuit with G and the other edges of T. \
    Then next * θ lists G ∪ T. Under these hypotheses θ exchanges the two entries of \
    every edge of T, which are the edge and its mate, so that next * θ exchanges the \
    successors of every such pair at once; the proof derives this, and it is not part \
    of the registered statement. Deviations: the paper's example merges the lists of \
    the vertices of a tree; here the lists before the merge are those of the classes \
    of an edge set G, so that lists that were merged before are merged further, and T \
    is a forest relative to G (for G = ∅ the hypothesis is IsAcyclic ends T). mul_swap \
    takes any two stored entries at the two ends of e, not only e and its mate. The \
    paper's remark that the merging fails if an edge of T or its mate is missing from \
    the lists is not formalized: θ moves stored entries only. Finiteness: mul_swap \
    asks that the list of a be finite, and mul that finitely many entries be stored; \
    the type of entries may be infinite. Some such condition is needed: exchanging the \
    successors of two entries in different infinite cycles gives two infinite cycles \
    again, each with one half of both; this argument was made by hand and is not a \
    Lean statement."
