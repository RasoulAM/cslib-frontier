/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.SetCircuit.Hardness
import CslibFrontier.Computability.SetCircuit.Hardness.Witness

/-!
# Collected results: membership for circuits over sets with two complex multiplications and one
complex addition is hard for `TT(K)`
-/

open Cslib.SetCircuit

register_result "set-circuit-mc21-tt-hard" where
  title := "MC_{2,1} for circuits over sets of naturals is many-one hard for TT(K), even at query 0"
  topic := "computability"
  sources := [
    { paper := Anonymous2026SetCircuits, theorem := "Theorem 3.1 (lower bound) and Lemma 3.5",
      locator := "paper.pdf at 927c97c4cce007f3667047c57d3002d389da8283, Section 3 (Theorem 3.1 \
        and its proof, Lemma 3.5) with Sections 4-7 (Lemmas 4.2-7.6)" }
  ]
  theorems := [exists_reduction_MCRestricted]
  corollaries := [
    Cslib.SetCircuit.Hardness.exists_witness,
    exists_reduction_exists_circuit,
    exists_reduction_MC,
    manyOneReducible_halting_MC,
    manyOneReducible_not_halting_MC,
    not_rePred_MC,
    not_rePred_not_MC,
    manyOneReducible_halting_MCRestricted,
    manyOneReducible_not_halting_MCRestricted,
    not_rePred_MCRestricted,
    not_rePred_not_MCRestricted
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by source-check-codex-edemaine-24820 on \
    2026-12-31 at d7dd004c59 (cslib-frontier#24820) against Anonymous2026SetCircuits (paper.pdf \
    at 927c97c4cce007f3667047c57d3002d389da8283: Definitions 2.1-2.2 pp. 2-3, Theorem 3.1 \
    pp. 3-4, Corollary 3.3 p. 4, Lemma 3.5 pp. 4 and 11-12, Lemma 6.2 p. 9). Accepted \
    deviations: Lemma 3.5 over all natural labels with exceptional nonmembers sent to 0, and only \
    the hardness direction of Lemma 6.2; both are stated in scope."
  scope := "Circuits are flat lists of gates (const, union, inter, compl, add, mul) in topological \
    order, the codes of cslib circuits over the signature of these operations with their library \
    semantics (mem_MC_iff_exists_circuit); a sum or product is complex when neither predecessor \
    is an input gate. Every set A \
    computably truth-table reducible to the Kleene halting set (computable query count, query map \
    and Boolean combiner) many-one reduces, by a computable map, to membership of 0 in circuits \
    with at most two complex multiplications and one complex addition. Only the lower bound of \
    Theorem 3.1 is formalized; the upper bound (MC in TT(K), Barth et al. 2017, Corollary 16(3)) \
    and hence completeness, Theorem 3.2 (MC_{1,3}) and Proposition 3.7 are not. Lemma 3.5 is \
    formalized only in its hardness direction, for a variant over all natural labels: the source \
    defines H_B over positive labels and sends exceptional nonmembers to a positive label \
    outside H_B, while exists_witness takes h : N -> N and sends them to 0, which divides no \
    output of B because every output is positive. Decidability of I(B) and Sigma_1-membership \
    of H_B are not proved. Of Lemma 6.2, which states that the first-return set of some \
    Fractran program without the prime 3 is Sigma_1-complete, only the hardness direction is \
    formalized (Fractran.exists_halting_reduces), by simulating cslib's multi-tape Turing \
    machines by Minsky counter machines and compiling these to Fractran (Conway). \
    The power of three Q above every numerator is 3^L instead of the least one, and the \
    exponent A of Lemma 7.6 is built explicitly instead of by counting. The corollaries give \
    the same reduction to the unrestricted problem MC, and Corollary 3.3's consequence that MC \
    and MC_{2,1} are neither computably enumerable nor co-computably enumerable, from many-one \
    reductions of the halting set and its complement."
