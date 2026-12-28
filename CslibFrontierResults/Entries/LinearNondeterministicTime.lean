/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime

/-!
# Collected results: sharp linear-time nondeterministic hierarchy
-/

register_result "linear-nondeterministic-time-hierarchy" where
  title := "Sharp linear-time nondeterministic hierarchy: NTIME(n) ⊂ NTIME(n · g(n)) and \
    NTIME(n) ⊂ NTIME(n · log* n)"
  topic := "time complexity"
  sources := [
    { paper := Cook1973,
      theorem := unverified,
      locator := unverified },
    { paper := SeiferasFischerMeyer1978,
      theorem := unverified,
      locator := unverified },
    { paper := Zak1983,
      theorem := unverified,
      locator := unverified },
    { paper := PaulPippengerSzemerediTrotter1983,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NTIME_id_ssubset_NTIME_of_unbounded,
    Cslib.Complexity.NTIME_id_ssubset_NTIME_mul_logStar
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): Lean \
    statements and definitions in Hierarchy/LinearNondeterministicTime.lean were inspected and \
    show no internal defects, but none of the four cited primary papers (Cook1973, \
    SeiferasFischerMeyer1978, Zak1983, PaulPippengerSzemerediTrotter1983) could be retrieved \
    directly due to publisher paywalls and anti-bot gates."
  scope := "Native multi-tape nondeterministic time (NTIME encBits, constant factors absorbed) \
    over binary words. NTIME_id_ssubset_NTIME_of_unbounded separates NTIME encBits id from \
    NTIME encBits (fun n => n * g n) for every monotone, unbounded g : ℕ → ℕ satisfying \
    ComputableInPolyTime g encNat encUnary (which enforces g n ≤ poly(log n); faster unbounded \
    functions follow immediately by NTIME_mono). NTIME_id_ssubset_NTIME_mul_logStar \
    instantiates this at g n = Nat.logStar n + 1, yielding \
    NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1)). Exact theorem numbers \
    and locators in Cook1973, SeiferasFischerMeyer1978, Zak1983, and \
    PaulPippengerSzemerediTrotter1983 are marked unverified pending direct inspection of the \
    primary PDFs."
