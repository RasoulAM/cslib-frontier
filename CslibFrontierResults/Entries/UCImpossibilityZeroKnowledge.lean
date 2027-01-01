/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgePlainModelPPT
import CslibFrontier.Crypto.Protocols.UC.Impossibility.ZeroKnowledgeTypedPush

/-!
# Collected results: impossibility of plain-model UC zero knowledge
-/

register_result "uc-impossibility-zero-knowledge" where
  title := "Impossibility of plain-model UC zero knowledge for hard relations, with a concrete \
    witness-extraction bound and its typed-push form"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.PlainZKProtocol.not_emulatesOn_fzk
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.zkSplitAcceptProb_le_extract_add_advantage,
    Cslib.Crypto.Protocols.UC.zkSplitAcceptProb_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.PlainZKProtocol.acceptProb_le_extract_add_advantage,
    Cslib.Crypto.Protocols.UC.negligible_zkSplitGame_of_close,
    Cslib.Crypto.Protocols.UC.negligible_zkSplitGame_of_emulatesOn,
    Cslib.Crypto.Protocols.UC.isPPT_extractWitness,
    Cslib.Crypto.Protocols.UC.isEfficient_relay,
    Cslib.Crypto.Protocols.UC.canonicalWitnessProtocol_realizes,
    Cslib.Crypto.Protocols.UC.succProbability_extractWitness_canonicalWitnessSim,
    Cslib.Crypto.Protocols.UC.TypedPush.zkSplitAcceptProb_le_extract_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.zkSplitAcceptProb_le_of_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.negligible_zkSplitGame_of_typedPush_close,
    Cslib.Crypto.Protocols.UC.fzk_isPPT,
    Cslib.Crypto.Protocols.UC.fzk_witness_invariant,
    Cslib.Crypto.Protocols.UC.handle_fzk_proved
  ]
  review := .recorded
  scope := "Independent quantitative formulation in this library's pull-port UC model (static \
    corruption, dummy adversary) and UC.TypedPush extension for the witness-submission \
    zero-knowledge functionality fzk R; Canetti-Fischlin [CanettiFischlin2001] is cited in module \
    docstrings as background motivation only. (1) Unconditional bound: for every protocol, \
    relation, message schedule and pair of simulators, the probability that an honest verifier \
    accepts an honest prover across two independent sessions sharing only the scheduled messages \
    is at most the probability that an extractor given only the statement finds a witness, plus \
    the two distinguishing advantages; also with explicit call budgets. For message-passing \
    protocols without setup this is the completeness of the honest run. (2) Computational \
    impossibility: a strict-PPT message-passing protocol over a finite alphabet with polynomially \
    many rounds and non-negligible completeness does not UC-emulate fzk R \
    (Computational.EmulatesOn from zkCostSource to Profile.all, which strictly implies \
    Profile.execCut via EmulatesOn.mono; ExecCap is derived automatically from strict PPT and \
    polynomial request cost) when R has a strict-PPT decider, Gen is a strict-PPT instance \
    generator producing valid pairs, and witnesses are hard to find for uniform strict-PPT \
    algorithms (WitnessHard). Hardness (WitnessHard) is a hypothesis and is not proved for any \
    relation. (3) Positive result: in the call-bounded sense of Realizes, where local computation \
    is free, every relation is realized, and the bound in (1) is attained; a closed EmulatesOn \
    witness on zkCostSource -> Profile.all is also exhibited for a finite relation. (4) Typed-push \
    versions of (1) and of the bound for fixed simulators, for embedded pull components at \
    sufficient scheduler fuel. Not covered: adaptive corruption, non-uniform adversaries, native \
    push adversaries."
