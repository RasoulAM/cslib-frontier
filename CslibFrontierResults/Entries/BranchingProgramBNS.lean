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
# Babai–Nisan–Szegedy time–space tradeoffs for oblivious branching programs
-/

register_result "babai-nisan-szegedy-oblivious-bp-timespace" where
  title := "Babai–Nisan–Szegedy time–space tradeoffs for oblivious branching programs"
  topic := "circuit complexity"
  sources := [
    { paper := BabaiNisanSzegedy1992, theorem := unverified, locator := unverified },
    { paper := Jukna2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.BranchingPrograms.bns_obliviousBP_timeSpace_tradeoff,
    Cslib.BranchingPrograms.bns_branchingProgram_timeSpace_tradeoff,
    Cslib.BranchingPrograms.bns_randomizedObliviousBP_timeSpace_tradeoff
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    BabaiNisanSzegedy1992 (JCSS 45(2):204-232) is paywalled and unavailable, and retrieved \
    Jukna2012 (bool-V7.pdf, SHA-256 c8eef126) does not contain the BNS oblivious BP time-space \
    tradeoff (only NOF GIP in section 5.6 and Alon-Maass in section 15.5). Lean statements and \
    definitions in TimeSpaceBNS.lean were inspected with no internal defects found; not human \
    review."
  scope := "Unconditional Babai–Nisan–Szegedy time–space tradeoffs on the explicit \
    pointer-indexed generalized inner product slice labeledGIPSlice n : BitString n → Bool \
    (splitting n bits into n / 2 data bits and n - n / 2 control bits with field width \
    bw := labeledGIPBitWidth n = Nat.clog 2 (n / 2 + 1) + 1). Covers deterministic \
    ObliviousBP (Fin n) Bool W T (1 ≤ W), canonical oblivious BranchingProgram (Fin n) Bool \
    (P.RunsInTime T, P.IsOblivious T, size P.size), and fixed-schedule 1 / 3-error \
    RandomizedObliviousBP (Fin n) Bool W T (1 ≤ W). Setting d := max 1 (2 * T / (n / 2)) and \
    m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw)), under \
    8 * d ≤ n / 2 and the control-header fit guard 2 * bw ≤ n - n / 2 (holding for all \
    n ≥ 19 and avoiding truncated Nat subtraction underflow at n ∈ {16, 17, 18}), proves \
    2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W) (deterministic) and \
    2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 W + 2) (1 / 3-error randomized). \
    General non-oblivious branching programs and variable-schedule randomized oblivious BPs \
    are outside scope."
