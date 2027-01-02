/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfMultiParty

/-!
# Collected results: multi-round reactive SFE over multiparty malicious GMW hybrids
-/

register_result "uc-reactive-sfe-of-multiparty" where
  title := "Synchronous-barrier intermediate step: multi-round reactive n-party SFE emulation \
    over multiparty malicious GMW hybrids"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.reactiveSFEOfHCom2OT_emulatesOn_execCut_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.reactiveSFEOfBC_emulatesOn_execCut_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.reactiveSFEOfHCom2_emulatesOn_execCut_of_syncBarrier
  ]
  review := .recorded
  scope := "Original library composition (original := true, sources := []; intermediate step \
    toward #1212, #5285, and #10521; neither unrestricted Computational.Realizes nor \
    Computational.BoundedEmulation) in this library's constant-party (fixed n >= 1 for word-port \
    emulation, all n : Nat for pointwise advantage, exact n <= 1 simulation, and negligibility), \
    single-session, static-corruption, pull-based, uniform strict-PPT word-port UC model with zero \
    computational hardness assumptions relative to the local ideal subroutines. Cites Canetti2020, \
    Goldreich2004, and BrassardCrepeauRobert1987 only as background context; no equivalence with \
    interactive Turing machine UC is claimed. Composes reactiveSFEHybrid for deterministic \
    polynomial-time transitions with all three multiparty malicious GMW hybrids (specializing \
    directly to fReactiveSFECircuitFamily via reactiveSFECircuitFamily_eval_eq, and compiling F \
    once in exists_reactiveSFEOfMultiParty_emulatesOn_of_syncBarrier): (1) reactiveSFEProtocolOfBC \
    over explicit local broadcast fMultiBCWord, fMultiHComWord, and pairwise fHComMulWord \
    (computable protocol and simulator; eliminates the shared AuthGMWWordState.HybridState.pub \
    transcript); (2) reactiveSFEProtocolOfHCom2 over local pairwise fHCom2Word and pairwise \
    fHComMulWord (computable protocol and simulator; eliminates fMultiHComWord while retaining \
    implicit non-equivocating authenticated broadcast transcripts \
    AuthGMWWordState.HybridState.pub and MultiHComHybridWordState.pub); and (3) \
    reactiveSFEProtocolOfHCom2OT over local pairwise fHCom2Word and nested dynamic-SID local \
    fot Bool oriented pair0 e -> pair1 e inside dynStringOTWordProtocol (eliminates fMultiHComWord \
    and fHComMulWord while retaining implicit authenticated broadcast transcripts, inline \
    authenticated channels in stringOTHybrid and comAndHybridWord, and adversary-supplied \
    challenge bit lists). All three hybrids retain monolithic synchronous \
    AuthGMWNetQ.finalizeWire (with direct i in Cset branching and implicit mpGMWPairLinIn relay) \
    and Finset.Nonempty-gated synchronous AuthGMWNetQ.abort (plus MultiHComNetQ.abort in \
    reactiveSFEProtocolOfHCom2 and reactiveSFEProtocolOfHCom2OT), and all subroutines are local \
    (non-global). Negligibility requires PolynomiallyBounded (reactiveSFECap n cfg C) (and \
    PolynomiallyBounded q for reactiveSFEOfHCom2OTErr; not claimed for super-polynomial circuit \
    families). Source profiles restrict general adversaries to SteadyAdversaryAdmissible (#5293; \
    dummyAdversary eligible); Profile.execCut targets pair with HasPolyRequestCost environments \
    (#10521, dropping any call bound for reactiveSFEProtocolOfHCom2OT on every Cset, including \
    non-downward-closed sets), while uncapped Profile.all targets carry no Computational.ExecCap \
    and use True (reactiveSFEOfBCSource, reactiveSFEOfHCom2Source) or \
    downward-closed-or-external-call-bounded (reactiveSFEOfHCom2OTSource) via \
    ProbOracleComp.IsQueryBounded (reactiveSFEOfHCom2OTCallSource requires Adversary.IsPPT via \
    Eligible and scopes the call bound to z in (draw kappa).eval.support). Protocol IsPPT, \
    real-side ExecCap, and closed real IsPPT require only binary cfg.maxRounds and no steadiness \
    on the adversary (Adversary.IsPPT and AdversaryRequestCostBounded on the adversary alongside \
    [NeZero n], environment IsPPT/HasPolyRequestCost, and polynomial-time parameter/circuit \
    hypotheses); closed ideal IsPPT likewise requires no steadiness on the adversary and no \
    separate F computability premise. Computational.Close quantifies over uniform strict-PPT \
    auxiliary-input samplers."
