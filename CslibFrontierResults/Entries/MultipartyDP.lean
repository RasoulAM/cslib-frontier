/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.Multiparty

/-!
# Collected results: multiparty and local differential privacy
-/

register_result "vadhan2016-multiparty-local-dp" where
  title := "Multiparty differential privacy, local randomized response, \
    and Ω(1/√n) local optimality"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Sections 9.1–9.2, Definition 9.1, Theorem 9.2, and Theorem 9.3",
      locator := "August 9, 2016 tutorial manuscript, §§9.1–9.2, printed pp. 73–75 \
        (PDF pp. 74–76)" }
  ]
  theorems := [
    Cslib.Privacy.multipartyDifferentiallyPrivate_iff_partyMsgsViewLaw,
    Cslib.Privacy.localDifferentiallyPrivate_localRandomizedResponseProtocol,
    Cslib.Privacy.localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding_le_one,
    Cslib.Privacy.localRandomizedResponseProtocol_outputLaw_error_ge_chebyshev,
    Cslib.Privacy.LocalDifferentiallyPrivate.exists_dataset_error_le,
    Cslib.Privacy.LocalDifferentiallyPrivate.exists_dataset_error_gt_one
  ]
  corollaries := [
    Cslib.Privacy.LocalDifferentiallyPrivate.transcriptLaw_differentiallyPrivate,
    Cslib.Privacy.LocalDifferentiallyPrivate.outputLaw_differentiallyPrivate,
    Cslib.Privacy.MultipartyDifferentiallyPrivate.of_oneRound,
    Cslib.Privacy.localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding,
    Cslib.Privacy.BroadcastProtocol.conditionalSnd_uniform_eq_pi,
    Cslib.Privacy.LocalDifferentiallyPrivate.posteriorBit_mem_Icc,
    Cslib.Privacy.LocalDifferentiallyPrivate.posteriorBit_mem_Ioo_one,
    Cslib.Privacy.LocalDifferentiallyPrivate.uniformTranscriptJoint_error_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author agent 6-point primary-source check (0 human reviews) \
    by tholop-source-multiparty-dp on 2026-12-23 at commit \
    8ac719f1cc862755097085ecb4202b7c156ccf36 against Vadhan2016 (August 9, 2016 tutorial \
    manuscript, SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, \
    §§9.1–9.2, printed pp. 73–75 / PDF pp. 74–76): verified source locators, opened definitions \
    (BroadcastProtocol, PartyComplView, PartyMsgsView, PartyAdjacent, \
    MultipartyDifferentiallyPrivate, LocalDifferentiallyPrivate, localRandomizedResponseProb, \
    localRandomizedResponseProtocol, uniformTranscriptJoint, partyConsistencyMass, posteriorBit), \
    all 6 primary theorems and 8 corollaries, deviation disclosures, formulas, and non-vacuous \
    witnesses; Beimel–Nissim–Omri (2008) and Chan–Shi–Song (2012) were not inspected directly and \
    are omitted from sources; agent review is not human review."
  scope := "Synchronous finite-round interactive multiparty broadcast protocols \
    (BroadcastProtocol ι In Rand Msg Out r) with arbitrary independent per-party discrete PMF \
    randomness (no finiteness assumption on In, Rand, Msg, or Out). Definition 9.1 is formalized \
    for passive adversaries controlling all parties other than k via PartyComplView and \
    MultipartyDifferentiallyPrivate (specializing to LocalDifferentiallyPrivate when each party \
    holds one row under trivial per-party adjacency, with exact equivalence to the reduced \
    P_k-message view in multipartyDifferentiallyPrivate_iff_partyMsgsViewLaw). Theorem 9.2 is \
    formalized via the 1-round local randomized response protocol \
    localRandomizedResponseProtocol q ε with coin bias p_ε = exp ε / (exp ε + 1), proving exact \
    (ε, 0)-local DP for all ε ≥ 0, exact Hoeffding accuracy \
    ((exp ε + 1) / (exp ε - 1)) · √(log (2 / β) / (2 n)) for all ε > 0, n ≠ 0, β > 0 (and \
    explicit (4 / ε) · √(log (2 / β) / (2 n)) on 0 < ε ≤ 1), and unconditional Chebyshev \
    accuracy 1 / (ε · √(β n)) for all ε > 0, n ≠ 0, β > 0. Theorem 9.3 is formalized for \
    arbitrary r-round interactive (ε, 0)-locally DP protocols on nonconstant counting queries \
    q : X → Bool: conditional independence X | T = t (conditionalSnd_uniform_eq_pi), posterior \
    bias bounds [1 / (exp ε + 1), exp ε / (exp ε + 1)] (posteriorBit_mem_Icc) and (1 / 4, 3 / 4) \
    at ε = 1 (posteriorBit_mem_Ioo_one), general non-asymptotic lower bound \
    Pr[|out - q(x)| ≤ α] ≤ (2 α n + 1) · √((exp ε + 1) / (2 (n + 1))) for all n ≠ 0 and α ≥ 0 \
    (exists_dataset_error_le), and literal (1, 0)-local DP high-probability lower bound \
    Pr[β / (4 √(2 n)) < |out - q(x)|] ≥ 1 - β whenever β > 0 and 8 / β ^ 2 ≤ n \
    (exists_dataset_error_gt_one). Deviations from Vadhan2016 §§9.1–9.2: (1) protocols have a \
    fixed finite round count r : ℕ rather than data-dependent stopping times (bounded-round \
    protocols embed by padding); (2) Theorem 9.2's Hoeffding O(√(log (2 / β)) / (ε √n)) rate \
    uses 0 < ε ≤ 1 (while Chebyshev gives 1 / (ε √(β n)) for all ε > 0, β > 0); (3) Theorem 9.3 \
    explicitly requires n ≠ 0 and (for failure probability β) 8 / β ^ 2 ≤ n (and corrects the \
    manuscript's p. 75 prose slip writing standard deviation Ω(1 / √n) for ∑ X_i rather than \
    (1 / n) ∑ X_i); (4) Vadhan2016 attributes Definition 9.1 to Beimel–Nissim–Omri (2008) and \
    Theorem 9.3 to Chan–Shi–Song (2012), which were not inspected directly here."
