/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Databases.Relational.GYO

/-!
# Collected results: GYO acyclic query recognition and join-tree construction

Registers the library-original GYO acyclicity recognition, ear-removal invariance, join-tree
construction, and Yannakakis evaluation pipeline (`original := true`, `sources := []`). The
algorithm is classical; the scope credits Graham (1979), Yu and Ozsoyoglu (1979), Beeri, Fagin,
Maier, and Yannakakis (1983), and Yannakakis (1981) and states the exact set-semantics,
full-query formulation used here.
-/

register_result "gyo-acyclic-query-join-tree" where
  title := "GYO ear removal decides join-tree existence, constructs a bag-preserving JoinTree, \
    and feeds Yannakakis's algorithm"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    Cslib.Database.hasJoinTree_erase_iff_of_isEar,
    Cslib.Database.buildJoinTree_isSome_iff,
    Cslib.Database.isAcyclicQuery_eq_true_iff,
    Cslib.Database.JoinTreePresentation.mem_evaluateTables
  ]
  corollaries := [
    Cslib.Database.buildJoinTreeOfList_isSome_iff,
    Cslib.Database.mem_evaluateAcyclic,
    Cslib.Database.JoinTreePresentation.table_reduce_transportTables
  ]
  review := .recorded
  reviewNote := "Awaiting separate-context non-author statement and definition check on the PR \
    (not human review)."
  scope := "Library-original set-semantics formulation of classical GYO reduction (Graham1979, \
    YuOzsoyoglu1979, BeeriFaginMaierYannakakis1983) composed with Yannakakis's full-reducer \
    algorithm (Yannakakis1981). Queries are families of finite attribute sets \
    bag : ι → Finset Attr indexed by occurrence identifiers ι (retaining distinct occurrences \
    even when two relations share an identical schema), with finite tables over arbitrary typed \
    columns D : Attr → Type* under set semantics and full conjunctive queries (all attributes in \
    the output, no projection). Zero-occurrence queries (an empty occurrence index type ι) have \
    no join tree and are rejected by design, whereas queries containing empty bags \
    (zero-attribute relation occurrences with bag i = ∅) are admitted. Removing any GYO ear \
    (including non-leaf nodes of a witnessing tree) preserves graph-theoretic join-tree existence \
    in both directions. For executable interfaces: isAcyclicQuery (and decidableHasJoinTree) \
    decides HasJoinTree requiring Fintype ι, DecidableEq ι, and DecidableEq Attr without any \
    order on ι; buildJoinTree and evaluateAcyclic additionally require LinearOrder ι (together \
    with Fintype ι, DecidableEq Attr, and ∀ a, DecidableEq (D a) for evaluation) to canonically \
    enumerate occurrences, while buildJoinTreeOfList builds an inductive JoinTreePresentation \
    using only DecidableEq ι and DecidableEq Attr given an explicit duplicate-free enumeration \
    (occ : List ι, occ.Nodup, ∀ i, i ∈ occ) without an occurrence order. Cast-free table \
    transport from any JoinTreePresentation evaluates to the exact set of query answers via \
    JoinTree.reduce and JoinTree.evaluate. No correspondence with a specific numbered theorem of \
    the cited papers is claimed, and no running-time or intermediate-size bounds are proved."
