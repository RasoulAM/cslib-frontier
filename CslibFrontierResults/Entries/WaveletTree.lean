/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.WaveletTree

/-!
# Collected results: static balanced wavelet tree for prefix rank and range quantiles

Independent formulation (`original := true`, `sources := []`) of static balanced wavelet trees for
prefix rank, range frequency, and range quantiles. Credits [GrossiGuptaVitter2003] for wavelet
trees and [GagiePuglisiTurpin2009] for wavelet-tree range quantile queries.
-/

register_result "wavelet-tree-rank-quantile" where
  title := "Static balanced wavelet tree for prefix rank, range frequency, and range quantiles"
  topic := "data structures"
  original := true
  sources := []
  theorems := [
    Cslib.DataStructure.BitRank.Valid.rank_eq_prefixSums_spec,
    Cslib.DataStructure.BitRank.Valid.filter_slice_eq,
    Cslib.DataStructure.WaveletTree.rank_build,
    Cslib.DataStructure.WaveletTree.rangeFreq_build,
    Cslib.DataStructure.WaveletTree.quantile_build,
    Cslib.DataStructure.WaveletTree.quantile_build_eq_none_iff,
    Cslib.DataStructure.WaveletTree.height_build,
    Cslib.DataStructure.WaveletTree.routingBits_build_le,
    Cslib.DataStructure.WaveletTree.tableEntries_build,
    Cslib.DataStructure.WaveletTree.countQueries_rankQ_build_le,
    Cslib.DataStructure.WaveletTree.countQueries_quantileQ_build_le,
    Cslib.DataStructure.WaveletTree.quantileQ_upperBound
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; makes no claim of \
    historical novelty or verified external source correspondence). Credits \
    GrossiGuptaVitter2003 for wavelet trees and GagiePuglisiTurpin2009 for wavelet-tree range \
    quantile queries. Formalizes a static balanced wavelet tree over alphabet Fin σ (σ ≥ 1) \
    built by balanced midpoint splits mid = (lo + hi) / 2 and stable list partitioning, with \
    exact height Nat.clog 2 σ. Each internal node holds a concrete routing bitmap and cumulative \
    Array ℕ prefix-ones table BitRank reusing the clamped prefix-length convention of \
    PrefixSums.spec. Proves exact prefix rank for all i (including i = xs.length and clamped \
    i > xs.length), exact half-open [l, r) range frequency via rank subtraction, and exact \
    zero-based half-open [l, r) range quantiles matching \
    ((xs.drop l).take (r - l)).mergeSort[k]? (returning none iff r - l ≤ k when r ≤ xs.length). \
    Accounts separately for raw routing bits (routingBits ≤ xs.length * Nat.clog 2 σ) and \
    concrete prefix-table entries (tableEntries = routingBits + (σ - 1)). Bounds bit-rank oracle \
    calls structurally via Cslib.FreeM over BitRankQuery (≤ Nat.clog 2 σ for prefix rank, \
    ≤ 2 * Nat.clog 2 σ for range frequency and range quantile, and Cslib.Query.UpperBound); \
    Word-RAM running time, succinct o(n) rank dictionaries, and high-order entropy compression \
    are not claimed."
