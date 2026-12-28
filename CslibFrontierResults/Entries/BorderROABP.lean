/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.BorderROABP

/-!
# Zero-blowup debordering, hitting sets, and exponential lower bounds for border ROABPs
-/

register_result "border-roabp-debordering-and-lower-bound" where
  title := "Zero-blowup debordering and exponential lower bound for border ROABPs"
  topic := "algebraic complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Arithmetic.rank_roabpHankel_le_of_isBorderROABPInOrder,
    Cslib.Circuits.Arithmetic.exists_exact_roabp_of_isBorderROABPInOrder,
    Cslib.Circuits.Arithmetic.isBorderROABP_iff_isROABP,
    Cslib.Circuits.Arithmetic.isAnyOrderBorderROABP_iff_isAnyOrderROABP,
    Cslib.Circuits.Arithmetic.two_pow_half_le_width_of_isBorderROABP
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author agent audit by \
    reviewer-t1-1c-shard5 on 2026-12-11 at commit 6234d7e3c2 (not human review). Checked all five \
    theorems and opened IsBorderROABPInOrder, IsBorderROABP, IsAnyOrderBorderROABP, Approximates, \
    roabpHankel, and borderROABPHardPoly, confirming characteristic-free soundness and \
    non-vacuity. Split from the hitting-set transfers so original border debordering and the \
    borderROABPHardPoly lower bound are not registered under exact-ROABP source theorems."
  scope := "Library-original formalization over an arbitrary field K (characteristic-free) and \
    Laurent-series approximations in K⸨X⸩ with unrestricted pole order and unrestricted layer \
    degree. Proves that every border ROABP of width w has split Hankel rank ≤ w and deborders \
    without width blowup to an exact ROABP of width w and individual degree ≤ δ \
    (isBorderROABP_iff_isROABP and isAnyOrderBorderROABP_iff_isAnyOrderROABP), using Nisan's \
    non-commutative rank characterization (Nisan1991NonCommutative) as a proof ingredient, and \
    establishes an unconditional 2 ^ (n / 2) width lower bound for borderROABPHardPoly K n across \
    all variable orders (for all n : ℕ)."

register_result "border-roabp-hitting-set-transfers" where
  title := "Characteristic-zero finite hitting-set transfers for border ROABPs"
  topic := "algebraic complexity"
  sources := [
    { paper := AgrawalGurjarKorwarSaxena2015,
      theorem := "Theorem 1 (unknown-order ROABP hitting set, transferred to border ROABPs)",
      locator := "arXiv:1406.7535, Section 1, p. 2" },
    { paper := Shpilka2026,
      theorem := "Theorem 1.1 (in characteristic zero, multilinear any-order ROABP hitting set, \
        transferred to border ROABPs)",
      locator := "ECCC TR26-314, Section 1.1 p. 3 and Section 3 pp. 6–9" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.isHittingSet_roabpHittingSet_border,
    Cslib.Circuits.Arithmetic.isHittingSet_anyOrderHittingSet_border_roabp
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.card_roabpHittingSet_le,
    Cslib.Circuits.Arithmetic.card_anyOrderHittingSet_le
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    AgrawalGurjarKorwarSaxena2015 (arXiv:1406.7535v1, SHA-256 fed685ab6775c044) §1 Theorem 1 (p. \
    2) was retrieved and matches isHittingSet_roabpHittingSet_border with the disclosed \
    noncomputable cardinality scope, but Shpilka2026 (ECCC TR26-314, sole source for \
    isHittingSet_anyOrderHittingSet_border_roabp and card_anyOrderHittingSet_le) could not be \
    retrieved because eccc.weizmann.ac.il returned 'Temporarily unavailable'. Prior attribution \
    repair at 6234d7e3c2 replaced misattributed ForbesShpilka2013 with Shpilka2026 and split from \
    border debordering."
  scope := "Over any field F of characteristic zero, transfers the library's exact-ROABP hitting \
    sets roabpHittingSet (AgrawalGurjarKorwarSaxena2015, quasipolynomial cardinality via \
    card_roabpHittingSet_le) and anyOrderHittingSet (Shpilka2026, characteristic zero only, \
    polynomial cardinality via card_anyOrderHittingSet_le) to unrestricted-pole-order, \
    unrestricted-layer-degree border ROABPs via zero-blowup debordering. Both roabpHittingSet \
    and anyOrderHittingSet are noncomputable finite sets (using Nat.find for primes); no \
    bit-complexity bound or timed hitting-set generator is proved here (#891)."
