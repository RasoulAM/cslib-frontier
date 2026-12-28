/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol
import CslibFrontier.Computability.Complexity.Parameterized.VertexCoverPacking

/-! # Oracle communication protocols and quadratic Vertex Cover sparsification lower bounds -/

register_result "dell-van-melkebeek-oracle-protocol-packing" where
  title := "Bounded-communication oracle protocols and real-exponent OR-packing collapse to \
    coNP/poly and coNP ⊆ NP/poly"
  topic := "parameterized complexity"
  sources := [
    { paper := DellVanMelkebeek2014,
      theorem := "Section 1.3, Lemma 1 (proved Section 3.2) and Section 3.2, Lemma 4 \
        (Complementary Witness Lemma, proved Section 6.1; deterministic Player 1)",
      locator := "J. ACM 61(4), Art. 23 (2014), author PDF \
        (pages.cs.wisc.edu/~dieter/Papers/sparsification-jacm.pdf), §1.3 pp. 23:5-23:6, \
        §3.2 pp. 23:10-23:11, §6.1 pp. 23:21-23:23" },
    { paper := BodlaenderJansenKratsch2014,
      theorem := "Section 3.2, Theorem 6 (bounded-cost OR-cross-composition collapse to \
        coNP/poly and NP ⊆ coNP/poly)",
      locator := "arXiv:1206.5941v1, §3.2 pp. 10-11" }
  ]
  theorems := [
    Cslib.Complexity.compl_mem_NPPoly_of_oracleProtocol_packing,
    Cslib.Complexity.coNP_subset_NPPoly_of_oracleProtocol_packing,
    Cslib.Complexity.PH_eq_SigmaP_three_of_oracleProtocol_packing,
    Cslib.Complexity.mem_coNPPoly_of_expOracleProtocol_realPacking,
    Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_realPacking,
    Cslib.Complexity.NP_subset_coNPPoly_of_expOracleProtocol_realPacking,
    Cslib.Complexity.PH_eq_SigmaP_three_of_expOracleProtocol_realPacking,
    Cslib.Complexity.mem_coNPPoly_of_expCompression_realPacking,
    Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_realPacking,
    Cslib.Complexity.NP_subset_coNPPoly_of_expCompression_realPacking,
    Cslib.Complexity.PH_eq_SigmaP_three_of_expCompression_realPacking,
    Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_packing,
    Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_packing
  ]
  review := .recorded
  reviewNote := "Lean statements upgraded to positive real d > 0, t^(1/d + o(1)) parameter cost, \
    general non-NP-hard L ∈ coNP/poly (and NP ⊆ coNP/poly, PH = Σ₃) for both oracle protocols and \
    compressions, without constraining κ (P l) outside r-equivalent lists (preserving the legacy \
    integer-d exact-s^d specializations). Prior pinned sources: DellVanMelkebeek2014 author J. ACM \
    PDF (https://pages.cs.wisc.edu/~dieter/Papers/sparsification-jacm.pdf, SHA-256 059c4923, §1.3 \
    Lemma 1 pp. 23:5-23:6, §3.2 Lemma 4 pp. 23:10-23:11, §6.1 pp. 23:21-23:23) and \
    BodlaenderJansenKratsch2014 (https://arxiv.org/pdf/1206.5941v1, SHA-256 4fe6cfd3, §3.2 Thm. 6 \
    pp. 10-11). Set to .recorded awaiting a separate-context delta primary-source check."
  scope := "Formalizes deterministic-Player-1 bounded-communication oracle protocols (Player 1 \
    runs a polynomial-time step function transmitting 1 bit per round; Player 2 is an unbounded \
    oracle with polynomially length-bounded replies; co-nondeterministic and randomized Player-1 \
    protocols are not covered) and proves the Complementary Witness Lemma generalized across \
    polynomial equivalence relations. The real-exponent packing theorems (*_realPacking) cover \
    arbitrary positive real d > 0, real e < d, and parameter cost f(t) = t^(1/d + o(1)) \
    (formulated as ∀ ε > 0, ∀ᶠ t, f t ≤ t^(1/d + ε), bridged from explicit t^(1/d + δ t) with \
    δ t → 0 by eventually_rpow_inv_add_of_tendsto_zero), yielding A ∈ coNP/poly for general A \
    (using a Decoder enc to parse certificate lists) and coNP ⊆ NP/poly, NP ⊆ coNP/poly, and \
    PH = Σ₃ when A is NP-hard, with κ (P l) unconstrained on non-equivalent lists. Legacy \
    integer-d exact-s^d specializations (coNP_subset_NPPoly_of_expOracleProtocol_packing and \
    coNP_subset_NPPoly_of_expCompression_packing, the latter taking global hκPoly because its \
    hparam only constrains s^d-length lists) are retained for downstream callers. Historical \
    credits: Fortnow-Santhanam (2011, instance compression) and Yap (1983, coNP ⊆ NP/poly → \
    PH = Σ₃), both paywalled / uninspected locally."

register_result "dell-van-melkebeek-vertex-cover-sparsification" where
  title := "Quadratic sparsification and kernelization lower bounds for Vertex Cover"
  topic := "parameterized complexity"
  sources := [
    { paper := DellVanMelkebeek2014,
      theorem := "Section 1.2, Theorem 2 (d = 2, O(|V|^{2-ε}) and O(k^{2-ε}) graph Vertex Cover \
        lower bounds, deterministic Player 1)",
      locator := "J. ACM 61(4), Art. 23 (2014), author PDF \
        (pages.cs.wisc.edu/~dieter/Papers/sparsification-jacm.pdf), §1.2 p. 23:4" }
  ]
  theorems := [
    Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices,
    Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_VertexCover_vertices,
    Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_vertices,
    Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param,
    Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_param,
    Cslib.Complexity.PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_vertices,
    Cslib.Complexity.VertexCover_hasExpCompression_two,
    Cslib.Complexity.VertexCover_hasExpOracleProtocol_two
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against DellVanMelkebeek2014 author J. ACM PDF \
    (https://pages.cs.wisc.edu/~dieter/Papers/sparsification-jacm.pdf, SHA-256 059c4923, §1.2 \
    Thm. 2 p. 23:4) and all 8 Lean declarations in VertexCoverPacking.lean (direct quadratic \
    IndependentSet packing for d = 2, deterministic Player 1, plus tight e = 2 upper bounds \
    witnessing non-vacuity; applies the BodlaenderJansenKratsch2014 §3.2 Thm. 6 framework \
    already cited in dell-van-melkebeek-oracle-protocol-packing rather than Dell–van Melkebeek \
    §3.1 Lemma 3). Historical credit Yap1983 (TCS paywalled) was not inspected directly and moved \
    from sources to scope/reviewNote."
  scope := "Constructs a polynomial-time quadratic OR-packing of IndependentSet into \
    IndependentSet and VertexCover, proving for every real e < 2 that any O(|V|^e) or O(k^e) \
    oracle protocol, compression, or kernelization for VertexCover collapses coNP ⊆ NP/poly \
    (and PH = Σ₃), matched by tight O(|V|^2) compression and oracle-protocol upper bounds via \
    vertexCoverMatrixCode. Covers ordinary graphs (d = 2); general d-uniform hypergraph vertex \
    cover (d ≥ 3) is not included. Historical credit: Yap (1983, coNP ⊆ NP/poly → PH = Σ₃, \
    paywalled / uninspected locally)."
