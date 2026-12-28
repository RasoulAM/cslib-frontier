/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.PointerChasing

/-! # Deterministic communication complexity of pointer chasing via the fixed-set lemma -/

section
open Cslib.Communication

register_result "viola-pointer-chasing-fixed-set-round-elimination" where
  title := "Viola: fixed-set round-elimination lower bound for deterministic pointer chasing"
  topic := "communication complexity"
  sources := [
    { paper := Viola2025,
      theorem := "Theorem 1",
      locator := "pp. 1–2, September 10, 2025 revision (arXiv:2507.08919v2)" }
  ]
  theorems := [
    exists_fixedSet_all_alive,
    no_alternatingProtocol_pointerChasingFrom,
    no_alternatingProtocol_pointerChasing,
    comm_gt_div_eight_of_computes,
    comm_add_rounds_gt_div_four_of_computes,
    depth_gt_div_eight_of_run_eq_pointerChasing,
    div_eight_lt_ecomplexityFun_pointerChasing,
    div_eight_lt_ecomplexityFun_pointerChasing_firstBit
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Viola2025 \
    (arXiv:2507.08919v2, 10 Sep 2025, Theorem 1, pp. 1-2): verified AlternatingProtocol, \
    NonEmptyRounds, IsFixedOn, unfixedDensity, IsAlive, IsBalanced/firstBit, and unrestricted \
    Protocol.ecomplexityFun bridge at k = n / 8; all 6 points match. Pinned source: \
    arXiv:2507.08919v2 (10 Sep 2025; https://arxiv.org/pdf/2507.08919v2, SHA-256 0e83ecaff12be63d)."
  scope := "Deterministic two-party k-pointer chasing on [n] = Fin n (n ≥ 2), with Alice holding \
    b and speaking first (P.run b a), Bob holding a, and starting pointer a[0] (or a[p₀] in \
    no_alternatingProtocol_pointerChasingFrom). Covers Theorem 1 with both unfixed-density \
    hypotheses |A| / n^(n - |F_A|) ≥ 2^(2s - n/4 + |F_A|) and |B| / n^(n - |F_B|) ≥ \
    2^(2s - n/4 + |F_B|) under NonEmptyRounds and strict liveness Pr_{a ∈ A}[a[0] = v] < 2 / n, \
    generalized via Cslib.BitString.IsBalanced f (2 * weight f = n, instantiated by firstBit for \
    even n). Deduces the real-valued n / 8 < P.comm lower bound for any k with nonempty rounds, \
    the n / 4 < P.comm + k tradeoff allowing zero-bit rounds, and the unrestricted-rounds \
    Protocol.ecomplexityFun lower bound strictly exceeding ⌊n / 8⌋ at chase length k = ⌊n / 8⌋ \
    via AlternatingProtocol.exists_ofProtocol."

end
