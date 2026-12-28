/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SearchBarrier
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Simon

/-!
# Collected results: relativized `BQP` separations and barriers (`BBBV1997`, `Simon1997`)
-/

register_result "bbbv-oracle-np-not-in-bqp" where
  title := "Bennett–Bernstein–Brassard–Vazirani: oracle separation NP^A ⊄ BQP^A and \
    relativization barrier"
  topic := "quantum complexity"
  sources := [
    { paper := BBBV1997,
      theorem := "Section 3.1, Theorem 3.3, Corollary 3.4, and oracle separation NP^A ⊄ BQP^A \
        (cf. Theorem 3.5)",
      locator := "arXiv:quant-ph/9701001v1 (1 Jan 1997, SHA-256 7ade70e3), §3.1 pp. 7–9" }
  ]
  theorems := [
    Cslib.Complexity.exists_NPWithOracle_not_subset_BQPWithOracle,
    Cslib.Complexity.exists_unaryLengthLanguage_notMem_BQPWithOracle,
    Cslib.Complexity.bbbv_relativization_barrier
  ]
  corollaries := [
    Cslib.Quantum.sum_sq_languageAcceptProb_plant_sub_le
  ]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against the open-access preprint arXiv:quant-ph/9701001v1 \
    (https://arxiv.org/pdf/quant-ph/9701001.pdf, 1 Jan 1997 / ms. 12 Dec 1996, 18 pp., SHA-256 \
    7ade70e3, §3.1 Theorem 3.1 p. 7, Definition 3.2 p. 7, Theorem 3.3 pp. 7–8, Corollary 3.4 \
    p. 8, Theorem 3.5 pp. 8–9). Checked all three primary theorems, \
    sum_sq_languageAcceptProb_plant_sub_le, and BQPWithOracle; published SIAM J. Comput. \
    26(5):1510–1523 (1997) pagination was not inspected."
  scope := "Unconditional on bit strings (encBits) in the uniform polynomial-time oracle \
    quantum circuit model (UniformOracleCircuitFamily with 10* query framing). Proves the \
    L² hybrid acceptance-probability bound ∑_y (p_y - p_∅)² ≤ 4 T² \
    (sum_sq_languageAcceptProb_plant_sub_le), constructs an oracle A whose unary-length \
    language lies in NP^A \\ BQP^A (exists_unaryLengthLanguage_notMem_BQPWithOracle, \
    exists_NPWithOracle_not_subset_BQPWithOracle), and combines this with the PSPACE-oracle \
    collapse to establish the two-sided relativization barrier (bbbv_relativization_barrier). \
    Only the existential oracle separation against polynomial-time BQP^A is proved; the \
    paper's random-oracle BQTime(o(2^(n/2))) statement is not formalized here."

register_result "simon-oracle-bpp-ssubset-bqp" where
  title := "Simon: oracle separation BPP^B ⊂ BQP^B and relativization barrier"
  topic := "quantum complexity"
  sources := [
    { paper := Simon1997,
      theorem := "Relativized exponential separation BPP^B ⊂ BQP^B",
      locator := "SIAM Journal on Computing 26(5), pp. 1474–1483 (1997), \
        DOI 10.1137/S0097539796298637" }
  ]
  theorems := [
    Cslib.Complexity.exists_BPPWithOracle_ssubset_BQPWithOracle,
    Cslib.Complexity.exists_PWithOracle_ssubset_BQPWithOracle,
    Cslib.Complexity.exists_isSimonOracle_simonLanguage_notMem_BPPWithOracle,
    Cslib.Complexity.simon_relativization_barrier
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    Simon1997 (SIAM J. Comput. 26(5), 1997, DOI 10.1137/S0097539796298637, and FOCS 1994) is \
    paywalled and no open-access PDF could be retrieved. All 4 Lean theorems in \
    Oracle/BQP/Simon.lean and supporting oracle class definitions were inspected and show no \
    internal defect, but direct primary-source verification remains blocked."
  scope := "Unconditional on bit strings (encBits), comparing probabilistic multi-tape oracle \
    Turing machines (BPPWithOracle, PWithOracle) against uniform polynomial-time oracle \
    quantum circuit families (BQPWithOracle). Constructs a diagonalized Simon promise oracle \
    B (IsSimonOracle B) whose unary decision language simonLanguage B lies in BQP^B \\ BPP^B, \
    deriving BPP^B ⊂ BQP^B, P^B ⊂ BQP^B, and the two-sided relativization barrier \
    (simon_relativization_barrier)."
