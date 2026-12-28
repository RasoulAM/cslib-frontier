/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.SAT.F2PolySystemSAT

/-!
# Collected results: sub-`2 ^ n` `GF(2)` polynomial-system SAT
-/

open Cslib.Algorithms.SAT

register_result "lptwy-f2-polysystem-sat" where
  title := "Sub-2^n randomized word-RAM satisfiability for degree-d GF(2) polynomial systems"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := LokshtanovPaturiTamakiWilliamsYu2017,
      theorem := "Theorem 1.1 and Lemma 3.3 (q = 2 randomized decision slice: 2^(n - n / (5 * d)) \
        for d >= 2 and 2^(n - n / (6 * max d 1)) for all d with 2^(-n) one-sided error; excludes \
        q > 2 and the specialized d = 2 exponent 0.8765)",
      locator := "Author copy polyEq.pdf (Princeton, 13 pp., SHA-256 \
        5a048bca43416172e6f102dba92086d069db935f640a8141bdb0fed26723d819), §1.1 Thm. 1.1 pp. 1-2, \
        §2 Lemma 2.2 pp. 4-5, and §3 Lemmas 3.1-3.3 pp. 5-6" }
  ]
  theorems := [
    lptwyPMF_false_of_not_satisfiable,
    lptwyPMF_true_ge_of_satisfiable,
    lptwyProgram_spec,
    lptwyProgram_reject_of_not_satisfiable,
    lptwyProgram_accept_ge_of_satisfiable,
    exists_lptwyWordRAMTime_lt_two_pow,
    exists_lptwyWordRAMTime_lt_two_pow_of_two_le
  ]
  corollaries := [
    exists_lptwyProgram_asymptotic_of_two_le,
    lptwyProgram_accept_two_mul_ge_of_satisfiable,
    lptwyWordRAMTime_lt_two_pow,
    not_readsWidth_lptwyProgram
  ]
  review := .recorded
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against LokshtanovPaturiTamakiWilliamsYu2017 \
    https://www.cs.princeton.edu/~hy2/files/polyEq.pdf (13 pp., SHA-256 5a048bca, §1.1 Thm. 1.1 \
    pp. 1–2, §3 Lemmas 3.1–3.3 pp. 5–6; SODA 2017 proceedings pagination not inspected). \
    Verified lptwyProgram, lptwyWordRAMTime, the original 6 primary theorems, and the original 3 \
    corollaries. Re-recorded as .recorded pending independent delta primary-source check for \
    modified exists_lptwyWordRAMTime_lt_two_pow (strengthened from 1/(12 * max d 1) to \
    1/(6 * max d 1) with polynomial reps and m + removed), newly added \
    exists_lptwyWordRAMTime_lt_two_pow_of_two_le and exists_lptwyProgram_asymptotic_of_two_le, \
    updated scope deviations, and §2 Lemma 2.2 locator (full PDF SHA-256 \
    5a048bca43416172e6f102dba92086d069db935f640a8141bdb0fed26723d819)."
  scope := "Certified width-blind randomized Cslib.WordRAM (Basis.standard) realization of a \
    zero-false-positive GF(2) variant of the LPTWY algorithm for syntactic multilinear systems \
    sys : F2PolySystem n m of degree <= d. For any word width w with \
    Fits w (lptwyWordBound d reps sys) and fuel T >= lptwyWordRAMTime d reps sys, lptwyProgram \
    halts within T instructions making at most lptwyRandCalls d reps 1-bit coin flips, has zero \
    false positives (lptwyProgram_reject_of_not_satisfiable), and accepts every satisfiable \
    degree-<= d system with probability >= 1 - (5/8)^reps (>= 1 - 2^(-k) for reps = 2 * k). \
    Whenever sys.syntaxSize <= A * (n + 1)^c (absorbing LPTWY's O* factor) and \
    reps <= B * (n + 1)^r for large enough n, lptwyWordRAMTime d reps sys is strictly below \
    2^(n - n / (5 * d)) for all d >= 2 (exists_lptwyWordRAMTime_lt_two_pow_of_two_le, matching \
    LPTWY's 1/(5k) saving for k > 2 without any n^(3d) factor) and strictly below \
    2^(n - n / (6 * max d 1)) for all d (exists_lptwyWordRAMTime_lt_two_pow); at reps = 2 * n \
    and d >= 2, exists_lptwyProgram_asymptotic_of_two_le combines halting within \
    2^(n - n / (5 * d)) instructions, zero false positives, and acceptance probability \
    >= 1 - 2^(-n). Explicit deviations from Theorem 1.1 / Lemma 3.3: (1) for d = 2, the unified \
    block split lptwyBlock n 2 = (2n - 38) / 17 gives < 2^(n - n / 10) (and stays above \
    2^((15/17) n) ~= 2^(0.8824 n)) rather than LPTWY's specialized quadratic bound \
    O*(2^(0.8765 n)); (2) this formalization uses a single shared random matrix R per copy, \
    2-FMT low-weight interpolation instead of symbolic monomial multiplication, and capped exact \
    suffix verification (B = 2^(n1 - n2)), giving strictly stronger zero-false-positive \
    one-sided error instead of Lemma 3.3's two-sided error with 2^(n') independent matrices; \
    (3) only the GF(2) decision problem is formalized (not general GF(q) for q > 2, deterministic \
    counting Theorem 1.2, Sigma-Pi-Sigma circuits Theorems 1.3-1.4, multitape TM bit-complexity \
    compilation, or a standalone peak-memory bound)."
