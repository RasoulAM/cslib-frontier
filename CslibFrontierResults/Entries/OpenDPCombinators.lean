/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.Combinators

/-!
# Collected results: OpenDP-style combinator framework for differential privacy
-/

register_result "opendp-core-combinators" where
  title := "OpenDP-style combinator framework: chaining, sequential and parallel composition, and \
    DP/RDP/zCDP bridges"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.Measurement.differentiallyPrivate_of_pure,
    Cslib.Privacy.Measurement.differentiallyPrivate,
    Cslib.Privacy.Measurement.renyiDifferentiallyPrivate,
    Cslib.Privacy.Measurement.zeroConcentratedDP,
    Cslib.Privacy.composeFin_close,
    Cslib.Privacy.adaptiveComposition_close,
    Cslib.Privacy.histogramL1Dist_mapHistogram_le,
    Cslib.Privacy.histogramL1Dist_filterHistogram_le,
    Cslib.Privacy.sum_histogramL1Dist_filterHistogram_eq,
    Cslib.Privacy.parallelPartition_close,
    Cslib.Privacy.parallelPartition_rowCount_close
  ]
  corollaries := [
    Cslib.Privacy.composeBudget_eq_sum,
    Cslib.Privacy.composeBudget_approxDPMeasure,
    Cslib.Privacy.adaptiveBudget_eq_sum,
    Cslib.Privacy.adaptiveBudget_approxDPMeasure
  ]
  review := .agentReviewed
  reviewNote := "Library-original independent formulation (original := true, sources := []); \
    separate-context non-author statement and definition check by tholop-source-opendp-combinators \
    at commit 364e01d9eb2b72349627ddae01dff8fb197ce291 (meaning hash 2dbd1c4b87c463ae; not human \
    review; full 6-point audit summary recorded at \
    https://github.com/cslib-community/cslib-frontier/pull/21037): SOURCE PASS \
    verifying all 11 registered theorems, 4 corollaries, opened definitions, standard axioms \
    [propext, Classical.choice, Quot.sound], and background citations including \
    GaboardiHayVadhan2024 arXiv:2403.11088v1 (SHA-256 15bdf57c, §§2.1-2.2, pp. 4-10)."
  scope := "Library-original Lean formalization of an OpenDP-style combinator calculus \
    (DataMetric, PrivacyMeasure, ComposablePrivacyMeasure, PrivacyMeasureMap, Transformation, and \
    Measurement) over exact PMF output distributions, inspired conceptually by \
    GaboardiHayVadhan2024 (§§2.1-2.2) without claiming numbered theorem correspondence to that \
    survey or to the uninspected May 2020 OpenDP manuscript. Covers pure DP, approximate \
    (ε, δ)-DP, order-α RDP (1 < α), and ρ-zCDP; heterogeneous Fin-indexed batch composition \
    (composeFin_close) and k-round adaptive composition (adaptiveComposition_close); 1-stable \
    histogram maps/filters and exact ℓ₁ partition decomposition; and measure-polymorphic \
    disjoint-partition parallel composition over nonempty finite partitions under both \
    HistogramAdjacent (parallelPartition_close) and HammingAdjacent \
    (parallelPartition_rowCount_close, explicitly accounting for both two-bucket migration and \
    single-bucket distance-2 replacement). Does not model floating-point arithmetic, fallible \
    transformations, interactive privacy filters/odometers, or continuous Measure-valued \
    mechanisms."
