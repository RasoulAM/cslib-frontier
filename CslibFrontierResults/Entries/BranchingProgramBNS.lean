/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.TimeSpaceBNS

/-!
# Babai-Nisan-Szegedy-style time-space tradeoffs for oblivious branching programs
-/

register_result "babai-nisan-szegedy-oblivious-bp-timespace" where
  title := "Babai-Nisan-Szegedy-style T = Omega(n log(n / (log n * log W))) time-space \
    tradeoffs for oblivious branching programs (k = Theta(T / n) regime)"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.BranchingPrograms.bns_obliviousBP_timeSpace_tradeoff,
    Cslib.BranchingPrograms.bns_branchingProgram_timeSpace_tradeoff,
    Cslib.BranchingPrograms.bns_randomizedObliviousBP_timeSpace_tradeoff
  ]
  corollaries := [
    Cslib.BranchingPrograms.labeledGIPLang_mem_P
  ]
  review := .recorded
  reviewNote := "Registered as an independent formulation (original := true, sources := []) for \
    the k = d + 1 = Theta(T / n) greedy-packing/Hall regime rather than claiming source coverage \
    of BabaiNisanSzegedy1992. Literature credit and unresolved correspondence: \
    BabaiNisanSzegedy1992 (JCSS 45(2):204-232) is paywalled and unavailable for primary-source \
    verification, and retrieved Jukna2012 (bool-V7.pdf, SHA-256 c8eef126) is background only \
    (NOF GIP in Section 5.6 and Alon-Maass in Section 15.5) and does not contain this BNS \
    oblivious BP time-space tradeoff. Not human review."
  scope := "Independent Babai-Nisan-Szegedy-style time-space tradeoffs (inspired by \
    BabaiNisanSzegedy1992, with NOF GIP and Alon-Maass background in Jukna2012 Sections 5.6 and \
    15.5; correspondence with full BabaiNisanSzegedy1992 remains open) on the explicit \
    pointer-indexed generalized inner product slice labeledGIPSlice n : BitString n -> Bool \
    (whose language labeledGIPLang is in Complexity.P encBits via labeledGIPLang_mem_P, \
    splitting n bits into n / 2 data bits and n - n / 2 control bits with field width \
    bw := labeledGIPBitWidth n = Nat.clog 2 (n / 2 + 1) + 1). Covers deterministic \
    ObliviousBP (Fin n) Bool W T (1 <= W), canonical oblivious BranchingProgram (Fin n) Bool \
    (P.RunsInTime T, P.IsOblivious T, size P.size), and fixed-schedule 1 / 3-error \
    RandomizedObliviousBP (Fin n) Bool W T (1 <= W). Setting d := max 1 (2 * T / (n / 2)) and \
    m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw)), under \
    8 * d <= n / 2 and the control-header fit guard 2 * bw <= n - n / 2 (holding for all \
    n >= 19 and avoiding truncated Nat subtraction underflow at n in {16, 17, 18}), proves \
    2 * m <= 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W) (deterministic) and \
    2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2) (1 / 3-error randomized). \
    Regime limitation: this k = d + 1 = Theta(T / n) greedy-packing/Hall construction yields \
    only the informal asymptotic regime T = Omega(n log(n / (log n * log W))) (trivial by \
    T = (1 / 8) * n * log_2 n, where d + 1 > (1 / 2) * log_2 n gives 4 ^ (d + 1) > n > 2 * m, \
    trivial at W = 1 randomized and W = 2 deterministic; with a 1 / log n pointer-encoding loss \
    at T = O(n) and constant-pass denominator 4 ^ (4 * r) = 256 ^ r from d = 4 * r), not the \
    full T = Omega(n log^2(n / S)) / Omega(n log^2 n) regime of BabaiNisanSzegedy1992. General \
    non-oblivious branching programs and variable-schedule randomized oblivious BPs are also \
    outside scope."
