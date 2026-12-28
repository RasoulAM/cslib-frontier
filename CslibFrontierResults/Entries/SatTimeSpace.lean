/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability

/-! # Time–space lower bounds for satisfiability -/

register_result "sat-time-space-lower-bound" where
  title := "Time–space lower bound for SAT: SAT is outside TISP(n^1.1, n^0.1)"
  topic := "time complexity"
  sources := [
    { paper := AroraBarak07, theorem := "Theorem 5.13",
      locator := "web draft dated 2007-01-08, Section 5.4, printed pp. 96–97, with Remark 5.14" }
  ]
  theorems := [Cslib.Complexity.SAT_notMem_TISP]
  scope := "Deterministic multitape machines with a read-only input tape, space counted as \
    visited work cells, on formulas in the binary encoding encCNF, with n the length of the \
    code. For q > 0 with p + 2 r < 2 q and p (p + 2 r) < 2 q², SAT is not decided by one machine \
    in time O(n^(p/q)) and space O(n^(r/q)); this includes TISP(n^1.1, n^0.1), the source's \
    Theorem 5.13. For machines with a sequential input tape this is not a frontier bound: as \
    TimeSpace/Separation.lean notes, crossing-sequence arguments already give T·S = Ω(n²) on \
    such machines (for instance for palindromes). The same bound for ThreeSAT is proved beside \
    it (ThreeSAT_notMem_TISP) and is not part of the source's statement. The space measure is \
    visited work cells, the library's convention (results/arora-barak-2007.md treats the \
    source's Definition 4.1, which counts ever-nonblank cells, as a source issue, because under \
    it every decidable problem is in constant space; Figure 4.1's caption says that the cells \
    used count). The time-bounded TISP class is not affected by that collapse, so for it the two \
    readings differ: the lower bound for the ever-nonblank reading, whose class is larger, is \
    not proved here, and the audit row for Theorem 5.13 stays Partial for this reason. Not \
    proved here either: the source's Remark 5.14, that the theorem also holds for machines with \
    random access to their tapes; its golden-ratio statement in full (for multitape machines a \
    step towards it is exists_SAT_notMem_TISP_rpow_of_lt_goldenRatio, which on a sequential \
    input tape is not a frontier bound either: Williams (2006, Section 1.5, footnote 1) reports \
    T·S = Ω(n²/polylog n) for SAT on multitape machines, by Santhanam's reduction, not proved \
    here); the \
    2 cos(π/7) exponent; co-nondeterministic or nondeterministic variants."
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against AroraBarak07 \
    web draft 2007-01-08 (Section 5.4, Theorem 5.13 and Remark 5.14, printed pp. 96-97, PDF pp. \
    112-113): faithful. SAT_notMem_TISP proves SAT not in TISP(O(n^(p/q)), O(n^(r/q))) for all q > \
    0 with p + 2r < 2q and p(p + 2r) < 2q^2, subsuming (1.1, 0.1) at p=11, r=1, q=10. All model \
    differences (visited work cells vs Definition 4.1 ever-nonblank cells, sequential read-only \
    input tape vs Remark 5.14 random-access tapes, and unproved RAM/golden-ratio extensions) are \
    explicitly disclosed in scope. Pinned source: Arora & Barak, 'Computational Complexity: A \
    Modern Approach', web draft dated 2007-01-08 \
    (https://theory.cs.princeton.edu/complexity/book.pdf, SHA-256: \
    da0881782a35bde6a0779a2eb1a8d480f39fbddf70bbb92824d1dc5550a033b2)."
