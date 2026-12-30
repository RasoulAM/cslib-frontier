/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordConcrete

/-!
# Collected results: concrete budgets, unforgeability, and separations for `multiSyncSigProtocol`
-/

register_result "uc-syncsig-multiword-concrete-budgets" where
  title := "Exact concrete query and call budgets for multiSyncSigProtocol and multiSyncSigSim"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isQueryBounded_sampleHonestKeysBounded,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigHybrid,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigHybrid_zero,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigHybrid_two,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigProtocol,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigSim_of_inactive,
    Cslib.Crypto.Protocols.UC.isBounded_multiSyncSigSim_of_inactive,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigSim_zero_pred,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_multiSyncSigSim_handle,
    Cslib.Crypto.Protocols.UC.exists_not_isQueryBounded_multiSyncSigSim_handle,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_multiSyncSigSim
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) in the fixed-party, fixed-round, multi-session, static-corruption, pull-based, \
    unbounded-local-computation UC port model over local fMultiSyncNet (no ITM UC equivalence). \
    ProbOracleComp.IsQueryBounded and Machine.IsExtQueryBounded charge 1 per external query and 0 \
    per private sample; OracleComp.IsQueryBounded and Machine.IsBounded charge 1 per query and \
    sample. Covers: (n - C.card) * qK coin-call bound for sampleHonestKeysBounded; exact 0/1/3 \
    per-activation external-query bound for multiSyncSigHybrid (0 if C = Finset.univ, 1 if \
    rounds = 0, else 3) with matching sharpness for every C ≠ Finset.univ (no honest-sender \
    hypothesis); 0 external queries for closed multiSyncSigProtocol; inactive-regime \
    (n = 0 ∨ cap κ = 0 ∨ rounds = 0) multiSyncSigSim external-query bound \
    multiSyncSigSimZeroBound (0 if n = 0 ∨ c = 0, 1 if C = ∅, else n), total-call bound \
    max ((n - C.card) * qK) (multiSyncSigSimZeroBound n (cap κ) C), and exact sharpness for all \
    1 ≤ n and 1 ≤ cap κ; and active-regime state-indexed bound n + 1 + st.bufferedCount, sharp \
    for every M : ℕ via advanceRound (the witnessing state is unreachable when C = ∅ and 0 < M, \
    since IsExtQueryBounded quantifies over all states), yielding ¬ IsExtQueryBounded B for all B."

register_result "uc-syncsig-multiword-concrete-security-and-separations" where
  title := "Exact zero-error regime, monitored unforgeability, and separations for \
    multiSyncSigProtocol"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExactMultiSyncSigRegime_of_le_one,
    Cslib.Crypto.Protocols.UC.eval_exec_multiSyncSigProtocol_of_exact,
    Cslib.Crypto.Protocols.UC.multiSyncSig_exact_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.multiSyncSig_exact_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.multiSyncSig_realizes_of_inactive,
    Cslib.Crypto.Protocols.UC.isCostBounded_multiSyncSigWatchEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_fMultiSyncSigWord_multiSyncSigWatchEnv,
    Cslib.Crypto.Protocols.UC.succProbability_multiSyncSigForgeGame_le,
    Cslib.Crypto.Protocols.UC.eval_multiSyncSigForgeGame_of_exact,
    Cslib.Crypto.Protocols.UC.multiSyncSig_indistinguishableWithin_of_eufCma_of_reduction_within,
    Cslib.Crypto.Protocols.UC.ucWithinCalls_multiSyncSigSenderForgeEnv,
    Cslib.Crypto.Protocols.UC.advantage_multiSyncSigSenderForgeEnv_eq,
    Cslib.Crypto.Protocols.UC.not_multiSyncSig_indistinguishableWithin_of_not_exact,
    Cslib.Crypto.Protocols.UC.not_multiSyncSig_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.not_multiSyncSig_realizes
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) for shared-key multiSyncSigProtocol over local fMultiSyncNet targeting \
    DolevStrong.fMultiSyncSigWord in the fixed-party, fixed-round, multi-session, \
    static-corruption, pull-based, unbounded-local-computation UC port model (no ITM UC \
    equivalence). Covers: (1) exact 0-error regime IsExactMultiSyncSigRegime \
    (rounds = 0 ∨ c = 0 ∨ C = ∅ ∨ C = Finset.univ, including n ≤ 1), unconditional execution \
    equality, 0-error Game.IndistinguishableWithin (general and dummy adversary), and statistical \
    call-bounded UC.Realizes for n = 0, rounds = 0, or ∀ κ, cap κ = 0 with no extra coin-call \
    bound on S.keyGen (replacing S.keyGen in multiSyncSigSim with a 1-call seeded sampler from \
    S.keyGen_ppt); (2) per-session honest-sender outer-interface forgery monitor \
    (tracks honest-sender payload origin only: payloads with signers = [k.sender] from acked \
    round-0 sendRound calls by honest k.sender, catching cross-session replay and not whitelisting \
    r >= 1 or malformed chains; stale/repeated round-0 calls also record them, and relay signature \
    forgeries on originated payloads or corrupted-sender sessions are not tracked) with 1:1 cost \
    preservation, ideal PMF.pure false for every adversary and C (no honest-sender hypothesis), \
    (n - C.card)-loss bound reducing to multiSyncSigForger with no cap factor, and PMF.pure false \
    on the exact regime; \
    (3) conditional algebraic EUF-CMA transfer \
    multiSyncSig_indistinguishableWithin_of_eufCma_of_reduction_within taking an explicit \
    caller-supplied reduction-membership hypothesis hMap outside IsExactMultiSyncSigRegime (not a \
    standalone computational theorem; error 0 if n ≤ 1 ∨ rounds = 0 ∨ cap κ = 0, else \
    (n - 1) * εF κ (mapRes κ r), no cap factor; any εF < 1 use must restrict WithinF \
    computationally since WordSignatureScheme.verify is deterministic); and (4) deterministic \
    zero-coin (n - C.card + 4)-call key-only forgery distinguisher multiSyncSigSenderForgeEnv \
    with exact advantage against every simulator (respecting tagSyncSigMsg and msgCap κ, where \
    [] passes even at msgCap κ = 0), yielding the fixed-C converse outside \
    IsExactMultiSyncSigRegime (for any WordSignatureScheme under unbounded local computation, so \
    neither rounds = 1 nor msgCap κ = 0 is exact when ∅ ⊂ C ⊂ Finset.univ and 0 < cap κ), \
    ucWithinCalls impossibility for 2 ≤ n, 1 ≤ rounds, 1 ≤ cap κ, 5 ≤ q, and ε κ q < 1, and \
    ¬ UC.Realizes for 2 ≤ n, 1 ≤ rounds, and ∃ᶠ κ in Filter.atTop, 0 < cap κ."
