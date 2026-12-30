/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup

/-!
# Collected results: adaptive UC with a shared global setup
-/

register_result "uc-adaptive-global-setup-composition" where
  title := "Adaptive UC composition with a shared global setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.AdaptiveGEmulatesDummyWithin.compose,
    Cslib.Crypto.Protocols.UC.AdaptiveGEmulatesWithin.compose,
    Cslib.Crypto.Protocols.UC.AdaptiveGEmulates.compose,
    Cslib.Crypto.Protocols.UC.adaptiveGExec_toGlobal,
    Cslib.Crypto.Protocols.UC.adaptiveGEmulatesWithin_empty_iff,
    Cslib.Crypto.Protocols.UC.adaptiveGEmulates_empty_iff
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's UC port \
    model: statistical emulation, budgets that count oracle calls and private samples but not \
    running time, a fixed number n of parties, and one subroutine session. One live instance of \
    the setup G serves the environment, the adversary or simulator, the calling protocol, and the \
    subroutine. The simulator cannot see or answer the environment's setup calls. Corruptions are \
    static or adaptive (CorruptionMode) in the snapshot model of UC.Adaptive: reports contain \
    views supplied by the protocol, not a write-once record of coins. Covers: (1) composition for \
    the dummy adversary, for concrete emulation, and for asymptotic emulation (the three compose \
    theorems). The calling protocol needs a polynomial call budget, and each of the three \
    protocols must either keep its views unchanged under corruption or record no history. The \
    simulator for the dummy adversary has budget pD + 2, and the environment budget in the error \
    term is explicit. (2) adaptiveGExec_toGlobal: when neither the adversary nor the environment \
    calls the setup, the execution equals the adaptive UC execution with a private copy of the \
    setup. (3) Over the empty setup, emulation is equivalent to adaptive UC emulation with the \
    same bounds. Model boundary: the setup is not told who calls it and is not notified of \
    corruptions. The calling protocol makes setup calls in the name of a party, and they are \
    refused once that party is corrupted, as subroutine calls are. Does not cover polynomial-time \
    machines, several or dynamically created sessions, write-once storage, or the composition \
    theorems of CanettiDPW2007 and Canetti2020, which the module docstrings cite as background \
    only."

register_result "uc-adaptive-global-setup-dummy" where
  title := "Completeness of the dummy adversary for adaptive UC with a shared global setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.AdaptiveGEmulatesDummyWithin.emulatesWithin,
    Cslib.Crypto.Protocols.UC.AdaptiveGEmulatesWithin.emulatesDummyWithin,
    Cslib.Crypto.Protocols.UC.adaptiveGEmulates_iff_adaptiveGEmulatesDummy
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in the model of \
    uc-adaptive-global-setup-composition: statistical emulation with call-bounded participants, a \
    fixed number of parties, snapshot corruptions, and one live setup shared by all participants. \
    A simulator for the dummy adversary with budget pD and error ε gives a simulator for every \
    adversary, with overhead X * (pD + 2) + (pD + 1) and with ε evaluated at the budget of the \
    environment that absorbs the adversary. The converse holds because the dummy adversary has \
    budget 1. The asymptotic form is an equivalence. The simulator may depend on the initial \
    corruption schedule, which the environment can observe. Does not cover polynomial-time \
    machines or the dummy-adversary statements of CanettiDPW2007 and Canetti2020."
