/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.Concrete

/-!
# Collected results: concrete budgets, bounds, and separations for `UCAttestation`
-/

register_result "uc-attestation-concrete-budgets" where
  title := "Concrete call and external-query budgets and tight lower bounds for UCAttestation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Attestation.attestHybrid_isBounded_one,
    Cslib.Crypto.Protocols.UC.Attestation.attestForgeMachine_isBounded_one,
    Cslib.Crypto.Protocols.UC.Attestation.attestForgeResource_isBounded_one,
    Cslib.Crypto.Protocols.UC.Attestation.attestForgeFamily_isBounded_one,
    Cslib.Crypto.Protocols.UC.Attestation.attestSim_isExtQueryBounded_two,
    Cslib.Crypto.Protocols.UC.Attestation.isExtQueryBounded_compSim_attestSim,
    Cslib.Crypto.Protocols.UC.Attestation.attestSim_isBounded_of_bounded,
    Cslib.Crypto.Protocols.UC.Attestation.isQueryBounded_attestCutForger,
    Cslib.Crypto.Protocols.UC.Attestation.isQueryBounded_quoteSigForger,
    Cslib.Crypto.Protocols.UC.Attestation.fixedQuoteCollisionForger_isQueryBounded_one,
    Cslib.Crypto.Protocols.UC.Attestation.attestHonestEnv_withinCalls,
    Cslib.Crypto.Protocols.UC.Attestation.rollbackEnv_withinCalls,
    Cslib.Crypto.Protocols.UC.Attestation.rollbackAdversary_isQueryBounded_four,
    Cslib.Crypto.Protocols.UC.Attestation.forgeQuoteEnv_withinCalls,
    Cslib.Crypto.Protocols.UC.Attestation.not_isExtQueryBounded_zero_attestHybrid,
    Cslib.Crypto.Protocols.UC.Attestation.not_isExtQueryBounded_one_attestSim,
    Cslib.Crypto.Protocols.UC.Attestation.not_isExtQueryBounded_zero_attestForgeMachine,
    Cslib.Crypto.Protocols.UC.Attestation.not_isExtQueryBounded_zero_attestForgeFamily,
    Cslib.Crypto.Protocols.UC.Attestation.not_isQueryBounded_zero_fixedQuoteCollisionForger
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in the library's pull-based, \
    static-corruption, two-party UC and oracle-computation model for the local non-executing \
    platform quote-signing construction (Canetti2020 and BonehShoup2023 are cited in the module \
    docstring as background only; no external source theorem is claimed). Covers init and \
    per-activation call budget 1 (Machine.IsBounded 1) for attestHybrid.toMachine, \
    attestForgeMachine, attestForgeResource, and attestForgeFamily, with matching non-zero \
    external-query lower bounds for attestHybrid.toMachine, attestForgeMachine, and \
    attestForgeFamily; per-activation external-query budget 2 for attestSim (tight: not \
    1-external-query bounded), composed external-query budget 2 * qA for \
    compSim (attestSim S H) A, and total call budget max (qKG + κ) (qSign + 2) for attestSim given \
    query budgets qKG on S.keyGen κ and qSign on S.sign sk msg (for all sk, msg); 1:1 \
    external-query preservation for attestCutForger (given a budget q on Z κ z for all \
    z in the support of draw κ) and quoteSigForger (given a budget q on the adversary for all \
    n-bit hash keys hk); tight 1-query budget for fixedQuoteCollisionForger; and explicit budgets \
    for attestHonestEnv (ucWithinCalls κ 15), rollbackEnv (ucWithinCalls κ 4), rollbackAdversary \
    (4 storage-oracle queries), and forgeQuoteEnv (ucWithinCalls κ 6). Budgets count oracle \
    queries and (for IsBounded/ucWithinCalls) sampling calls, not machine running time."

register_result "uc-attestation-concrete-bounds" where
  title := "Concrete reduction advantage bound and zero-error bounds for UCAttestation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Attestation.advantage_piPlatQuote_le_eufCma_add_collision,
    Cslib.Crypto.Protocols.UC.Attestation.piPlatQuote_corrupt_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.Attestation.rollbackGame_fplatQuote_succWithin_zero
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) for the local, two-party \
    (party 0 platform, party 1 verifier), non-executing, pull-based, static-corruption UC \
    platform quote-signing protocol piPlatQuote S H against fplatQuote and simulator \
    attestSim S H. Background context only: Canetti2020, BonehShoup2023, and Pass–Shi–Tramèr \
    (EUROCRYPT 2017); this is not a formalization of the global attested-execution setup G_att. \
    Covers: (1) advantage_piPlatQuote_le_eufCma_add_collision, bounding the Game.advantage of \
    draw-sampled executions of piPlatQuote S H (with A) and fplatQuote.toProtocol (with \
    compSim (attestSim S H) A) for any corruption set C : Finset (Fin 2) by the sum of \
    Game.succProbability for S.eufCmaGame on quoteSigForger H bound forger and \
    collisionGame H (fun _ _ => true) on quoteCollisionFinder S H forger, where \
    forger := attestCutForger S H C (absorbAdversary C A Z) draw cap cap, requiring the \
    RepliesFitOn reply-cap premise and the signature-length bound on S.sign outputs (under keys \
    sampled by S.keyGen κ) only when (0 : Fin 2) ∉ C (the advantage is 0 when 0 ∈ C); \
    (2) piPlatQuote_corrupt_indistinguishableWithin, exact 0-error Game.IndistinguishableWithin \
    for draw-sampled executions whenever (0 : Fin 2) ∈ C and for any resource predicate Within; \
    and (3) rollbackGame_fplatQuote_succWithin_zero, exact 0-error Game.SuccWithin for the \
    monotonic-counter idealized storage game rollbackGame true and any predicate Within. \
    Model boundary: only measured quote-signing and verifier-supplied (pk, hk) verification are \
    realized cryptographically; sealState/unsealState remain an idealized, plaintext, in-memory \
    storage ledger shared verbatim by piPlatQuote and fplatQuote (no AEAD/MAC sealed storage); \
    enclave programs are uninterpreted write-once tags with caller-supplied (inp, out); and \
    (pk, hk, sk) are sampled honestly at initialization (0 ∈ C exposes sk via getSecretKey \
    without rogue key choice or coin exposure). No hardness assumption is assumed and no \
    running-time bound is proved in this module."

register_result "uc-attestation-concrete-transfer-steps" where
  title := "Conditional transfer steps for UCAttestation concrete security \
    (assuming reduction admissibility)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Attestation.piPlatQuote_indistinguishableWithin_of_transfer,
    Cslib.Crypto.Protocols.UC.Attestation.quoteForge_succWithin_of_eufCma_collision_of_transfer
  ]
  review := .recorded
  scope := "Conditional transfer steps only (original := true, sources := []), not self-contained \
    concrete reductions and not a cited source endpoint. Both theorems take arbitrary \
    caller-supplied resource predicates (no fixed efficient adversary class), assume \
    Game.SuccWithin bounds εSig on S.eufCmaGame and εCR on collisionGame H (fun _ _ => true) plus \
    a signature-length bound across all κ, and directly assume that the explicit reductions \
    quoteSigForger and quoteCollisionFinder satisfy the caller's target admissibility predicates; \
    no resource or running-time bound on those reductions is proved in these two theorems. \
    Under those premises, piPlatQuote_indistinguishableWithin_of_transfer (also requiring \
    RepliesFitOn when (0 : Fin 2) ∉ C, with admissibility of quoteSigForger and \
    quoteCollisionFinder applied to attestCutForger required only when (0 : Fin 2) ∉ C) yields \
    Game.IndistinguishableWithin for sampler-drawn executions of piPlatQuote S H against \
    fplatQuote.toProtocol (with compSim (attestSim S H) A) with error 0 when 0 ∈ C and \
    εSig κ (mapSig κ r) + εCR κ (mapCR κ r) otherwise, and \
    quoteForge_succWithin_of_eufCma_collision_of_transfer yields Game.SuccWithin on \
    quoteForgeGame S H with error εSig κ (mapSig κ r) + εCR κ (mapCR κ r). Shares the local, \
    two-party, non-executing, idealized-ledger model boundary of uc-attestation-concrete-bounds."

register_result "uc-attestation-concrete-separations" where
  title := "Concrete broken-verifier, hash-collision, and rollback separations for UCAttestation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Attestation.succProbability_quoteForgeGame_acceptAllSig_eq_one,
    Cslib.Crypto.Protocols.UC.Attestation.succProbability_piPlatQuote_acceptAllSig_eq_one,
    Cslib.Crypto.Protocols.UC.Attestation.succProbability_fplatQuote_forgeQuoteEnv_eq_zero,
    Cslib.Crypto.Protocols.UC.Attestation.advantage_piPlatQuote_acceptAllSig_eq_one,
    Cslib.Crypto.Protocols.UC.Attestation.not_indistinguishableWithin_piPlatQuote_acceptAllSig,
    Cslib.Crypto.Protocols.UC.Attestation.not_succWithin_quoteForgeGame_of_collision,
    Cslib.Crypto.Protocols.UC.Attestation.not_succWithin_rollbackGame_noCounter,
    Cslib.Crypto.Protocols.UC.Attestation.not_indistinguishableWithin_fplatQuoteNoCounter_fplatQuote
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) of concrete separations in \
    the same local, two-party, non-executing, pull-based, static-corruption UCAttestation model \
    (no external source theorem claimed). Covers: (1) broken-verifier separation via the \
    always-accepting WordSignatureScheme acceptAllSig and 6-call environment forgeQuoteEnv: a \
    0-query forger wins quoteForgeGame acceptAllSig H with probability 1; forgeQuoteEnv succeeds \
    with probability 1 against piPlatQuote acceptAllSig H (dummy adversary, 0 ∉ C and 1 ∉ C) and \
    probability 0 against fplatQuote.toProtocol for any (even unbounded) simulator and any \
    corruption set C, giving exact UC.advantage 1 when 0 ∉ C and 1 ∉ C and refuting \
    Game.IndistinguishableWithin under ucWithinCalls for any simulator whenever 6 ≤ q and \
    ε κ q < 1 (witnessed at C = ∅); (2) key-independent collision refutation: for every \
    S : WordSignatureScheme and every H (no computability assumption on H and no caller-supplied \
    signature-length cap), distinct claims stmt₀ ≠ stmt₁ with \
    quoteMsg H hk stmt₀ = quoteMsg H hk stmt₁ for all n-bit hk refute Game.SuccWithin on \
    quoteForgeGame S H under Game.WithinAllQueries whenever 1 ≤ q and ε n q < 1 (query-bounded \
    only, not PPT-bounded; the asymptotic oracle-PPT counterpart is in QuoteGame.lean); and \
    (3) missing-counter rollback refutations: whenever 4 ≤ q and error < 1, refutes \
    Game.SuccWithin on rollbackGame false under Game.WithinAllQueries and \
    Game.IndistinguishableWithin between fplatQuoteNoCounter.toProtocol and fplatQuote.toProtocol \
    (for arbitrary, even unbounded, adversary and simulator) under ucWithinCalls (witnessed at \
    C = ∅). Minimality of the refutation thresholds is not asserted, and budgets count calls or \
    oracle queries rather than machine running time."
