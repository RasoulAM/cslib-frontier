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
import CslibFrontier.Computability.SetCircuit.UpperBound

/-!
# Collected results: membership for circuits over sets with two complex multiplications and one
complex addition is hard, and with the unrestricted problem complete, for `TT(K)`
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
    with at most two complex multiplications and one complex addition. This entry is the lower \
    bound of Theorem 3.1; the upper bound (MC in TT(K), Barth et al. 2017, Corollary 16(3)) and \
    completeness are the entry set-circuit-mc-tt-complete. Theorem 3.2 (MC_{1,3}) and \
    Proposition 3.7 are not formalized. Lemma 3.5 is \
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

register_result "set-circuit-mc-tt-complete" where
  title := "MC and MC_{2,1} for circuits over sets of naturals are many-one complete for TT(K)"
  topic := "computability"
  sources := [
    { paper := Anonymous2026SetCircuits, theorem := "Theorem 3.1, Corollary 3.3 and Lemma 3.4",
      locator := "paper.pdf at 927c97c4cce007f3667047c57d3002d389da8283, Section 3: Theorem 3.1 \
        (MC_{2,1}, p. 3, proof p. 4), Corollary 3.3 and its proof (unrestricted MC, p. 4), \
        Lemma 3.4 (upper bound, p. 4), Table 1 (p. 5)" },
    { paper := Barth2017EmptinessIntegerCircuits, theorem := "Corollary 16(3)",
      locator := "LIPIcs Vol. 83 Art. 33, Section 5.2, p. 33:8 (MC(union, intersection, \
        complement, +, x) in R_tt(Sigma_1))" }
  ]
  theorems := [
    ttReducible_halting_iff_exists_reduction_MCRestricted,
    ttReducible_halting_iff_exists_reduction_MC
  ]
  corollaries := [
    ttReducible_MC_halting,
    ttReducible_MCRestricted_halting
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by codex-edemaine-source-25559-delta on \
    2027-01-01 at dc7e07df6a (cslib-frontier#25559) against Anonymous2026SetCircuits (paper.pdf \
    at 927c97c4cce007f3667047c57d3002d389da8283: Theorem 3.1 p. 3, proof p. 4; Corollary 3.3 \
    and its proof p. 4; Lemma 3.4 p. 4; Table 1 p. 5) and Barth2017EmptinessIntegerCircuits \
    (Corollary 16(3), Section 5.2 p. 33:8), superseding an earlier locator objection. Accepted \
    deviations: topologically ordered gate lists with the last gate as output, and a direct proof \
    of the upper bound instead of Barth's transfer from emptiness; both are stated in scope."
  scope := "Circuits, their semantics and complex gates are as in set-circuit-mc21-tt-hard. A set \
    A of a Primcodable type is computably truth-table reducible to the Kleene halting set exactly \
    when some computable map f sends each a to a circuit with a in A iff 0 is in the output of the \
    well-formed circuit f a with at most two complex multiplications and one complex addition \
    (MC_{2,1}); likewise for the unrestricted problem MC. R_tt(Sigma_1) of Barth et al. is this \
    class, as the halting set is Sigma_1-complete. The hardness direction is \
    exists_reduction_MCRestricted, with the scope of set-circuit-mc21-tt-hard. The upper bound \
    MC <=_tt K (ttReducible_MC_halting, hence MCRestricted k l <=_tt K for all k, l) is proved \
    directly rather than through the emptiness problems of Barth et al.: the reduction asks, for \
    every gate k and every guess of which earlier gates are nonempty, whether gate k evaluated \
    under the guess has a member, a Sigma_1 question sent to the halting set; the combiner \
    recovers the true nonemptiness bits gate by gate and evaluates the output gate at the query."
