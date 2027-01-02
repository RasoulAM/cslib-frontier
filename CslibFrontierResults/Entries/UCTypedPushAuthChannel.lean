/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.TypedPush

/-!
# Collected results: push-semantics (`UC.TypedPush`) authenticated channel from signatures
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-typedpush-auth-channel" where
  title := "Embedded UC.TypedPush pull-bridge authenticated channel from signatures: \
    concrete and asymptotic EUF-CMA bounds, budgets, and sharpness separations \
    (two-party, single-message, static corruption, embedded key registration)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isQueryBounded_run_authChannel_typedPush,
    isQueryBounded_run_authChannelSig_typedPush,
    eval_run_authChannelSig_typedPush_none_eq_zero,
    isQueryBounded_ucForger_authChannel,
    eval_run_authChannel_typedPush_eq,
    authChannel_typedPush_indistinguishableWithin,
    authChannel_typedPush_close,
    eval_run_authChannelSig_typedPush_of_mem,
    authChannelSig_typedPush_corrupt_indistinguishableWithin,
    advantage_authChannelSig_typedPush_le_eufCma,
    closeTo_run_authChannelSig_typedPush_le_eufCma,
    authChannelSig_typedPush_close_of_eufCma,
    isPPT_exec_authChannelSig_typedPush,
    eval_run_authChannelSig_typedPush_fuel_sharp,
    advantage_authChannelSig_typedPush_forge_eq_one
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage; background context: #8377, #11047, #5293, and \
    #10521; Canetti2004, Canetti2020, and BonehShoup2023 are cited in the defining module as \
    background context only). \
    Lifts the two-party, single-message, static-corruption authenticated-channel protocol \
    authChannelProtocol D into the statically typed single-token push runtime UC.TypedPush via the \
    pull-bridge embedding ucTypedPushSystem (ucProtoComp, ucAdvComp, ucEnvComp), against \
    (fauth D.msg).toProtocol. Covers both the ideal-fsig layer (exact PMF (Option Bool) equality, \
    zero timeout, zero-error Game.IndistinguishableWithin on ucTypedPushGame, and \
    Computational.Close across all C : Finset (Fin 2) at explicit scheduler budgets \
    ucPullBridgeFuel bZ tA and ucPullBridgeFuel bZ (tA * 3), with no hardness or \
    domain-efficiency assumption) and the composed layer authChannelSigProtocol D S := \
    compose (authChannelProtocol D) (sigProtocol S) with black-box simulator \
    authChannelSigSim D S := compSim (authChannelSim D) (hybridSim (sigSim S)) (at most 6 external \
    queries per activation, independent of S.keyGen and S.sign private-coin usage). \
    At explicit scheduler budgets ucPullBridgeFuel bZ tA (real) and \
    ucPullBridgeFuel bZ (tA * 6) (ideal), establishes: (1) zero-timeout completion and \
    reachable-run sampling budgets via isQueryBounded_run_ucTypedPushSystem (given explicit \
    per-call sampling bounds qKG and qSign on S.keyGen and S.sign, and total-call bounds tA and \
    tZ); (2) exact-zero PMF (Option Bool) equality and zero-error Game.IndistinguishableWithin \
    when the sender is corrupted ((0 : Fin 2) ∈ C, covering {0} and {0, 1}); (3) concrete sampled \
    Game.advantage and pointwise CloseTo (total variation distance on PMF (Option Bool), including \
    none) bounded by the EUF-CMA success probability of ucForger on \
    Computational.innerTester (authChannelProtocol D) C A Z when (0 : Fin 2) ∉ C (covering ∅ and \
    {1}), with explicit signing-query bound 2 * (max tA 1 * bZ) (no explicit finite-control \
    runtime bound attached to ucForger); (4) under AuthChanDomains.Efficient D, \
    HybridProtocol.IsPPT for authChannelProtocol D (proved in sibling module \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/HybridCert.lean alongside \
    isRequestCostBounded_authChannelProtocol and the \
    pull-model call/query budgets), asymptotic Computational.Close from \
    WordSignatureScheme.EUFCMA (standard unrestricted-message adaptive EUF-CMA against uniform \
    strict oracle-PPT forgers; BonehShoup2023 Section 13.1, Attack Game 13.1 and Definition 13.2, \
    pp. 529–530) for strict-PPT AdversaryRequestCostBounded adversaries (no \
    SteadyAdversaryAdmissible required) and strict-PPT HasPolyRequestCost environments with \
    explicit external-query and fuel bounds, and assumption-free closed uniform strict-PPT \
    IsPPT encBool output laws for both real and ideal ucTypedPushSystem runs; and (5) sharpness \
    and boundary separations in ucTypedPushSystem: single-step sharpness of ucPullBridgeFuel bZ 1 \
    for every bZ : ℕ (TypedPush.repeatPushProbeEnv), and insecure-signature forgery \
    separation with advantage = 1 against every (even unbounded) simulator and every ideal fuel \
    budget when both parties are honest and S accepts a forged pair (m, σ) with m ≠ m₀ \
    (authSigForgeEnv). \
    Model boundary and limitations: quantifies strictly over embedded pull-model wrappers inside \
    ucTypedPushSystem, not arbitrary native PushComponent adversaries or EnvComponent \
    environments, and claims no equivalence to interactive Turing machine UC (Canetti2004, \
    Canetti2020). Fixed two parties (sender 0, receiver 1), single message, single session, \
    static corruption, adversary-scheduled steps, and explicit external-query and scheduler-fuel \
    budgets (not derived from strict-PPT alone). No fcert functionality exists in this library; \
    key registration uses an embedded, non-replaceable fauth D.key inside authChannelProtocol D. \
    In the corrupted-sender regime (0 : Fin 2) ∈ C, sigResource S enforces a sealed-key boundary \
    (the adversary controls party 0 only via inputs and neither learns sk nor chooses pk); when \
    C = {1}, the adversary can invoke party 1's verify port directly, so C = {1} remains in the \
    EUF-CMA regime. authChannelSig_typedPush_close_of_eufCma establishes Computational.Close \
    (over uniform strict-PPT auxiliary-input samplers, not non-uniform advice), not \
    Computational.EmulatesOn, Computational.Realizes, or Computational.BoundedEmulation; no \
    standalone monolithic Adversary.IsPPT certificate is proved for authChannelSigSim D S because \
    sigSim S does not clamp off-support secret keys and tickSign can emit signatures longer than \
    the constant-size tick request (#5293, #8377)."

end
