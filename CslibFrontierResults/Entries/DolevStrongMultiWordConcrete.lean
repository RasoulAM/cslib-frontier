/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordConcrete

/-!
# Collected results: concrete budgets, bounds, and separations for multi-word Dolev-Strong
-/

open Cslib.Crypto.Protocols.UC

register_result "uc-dolevstrong-multiword-concrete-budgets" where
  title := "Sharp concrete call and external-query budgets for multi-word Dolev-Strong"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    DolevStrong.multiDSHybrid_isBounded,
    DolevStrong.multiDSHybrid_isBounded_zero,
    DolevStrong.not_isExtQueryBounded_one_multiDSHybrid,
    DolevStrong.compose_multiDSHybrid_fMultiSyncSigWord_isBounded_zero,
    DolevStrong.multiDSWordSim_isBounded_zero,
    DolevStrong.not_isExtQueryBounded_one_multiDSWordSim,
    DolevStrong.multiDSWordSimOfEUFCMA_isExtQueryBounded_zero,
    DolevStrong.not_isExtQueryBounded_one_multiDSWordSimOfEUFCMA
  ]
  review := .recorded
  scope := "Library-original per-activation call and external-query bounds in the fixed-n, \
    fixed-t, static-corruption, pull-based, monolithic-state UC port model for multi-session \
    word-state Dolev-Strong (multiDSHybrid, UC.compose with fMultiSyncSigWord, multiDSWordSim, \
    and the 0-query drop and 1-query lower bound for multiDSWordSimOfEUFCMA, complementing \
    isQueryBounded_multiDSWordSimOfEUFCMA in MultiWordOfEUFCMARealize). Machine.IsBounded charges \
    1 per external query and 1 per private coin; Machine.IsExtQueryBounded charges external \
    queries only. Does not formalize Dolev-Strong 1983 O(n^2) message complexity."

register_result "uc-dolevstrong-multiword-concrete-realization" where
  title := "Concrete UC realization and conditional EUF-CMA transfer for multi-word Dolev-Strong"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    DolevStrong.multiDSWord_indistinguishableWithin_of_card_le,
    DolevStrong.multiDSWord_compose_indistinguishableWithin_of_card_le,
    DolevStrong.multiDSWord_indistinguishableWithin_dummy,
    DolevStrong.multiDSWord_indistinguishableWithin,
    DolevStrong.multiDSWord_indistinguishableWithin_of_cap_zero,
    DolevStrong.multiDSWordOfEUFCMA_empty_or_univ_indistinguishableWithin,
    DolevStrong.multiDSWordOfEUFCMA_indistinguishableWithin_of_eufCma_of_reduction_within
  ]
  review := .recorded
  scope := "Library-original concrete Game.IndistinguishableWithin bounds for multiDSWordProtocol \
    (and its explicit UC.compose form) and multiDSWordProtocolOfEUFCMA against fMultiBCWord in the \
    static-corruption UC port model with unbounded local computation (no equivalence with ITM UC). \
    Hybrid realization and empty/full-corruption or zero-cap endpoints are unconditional at error \
    0. The EUF-CMA transfer is a conditional algebraic helper assuming caller-supplied \
    admissibility of multiSyncSigForger under WithinSig (not a standalone computational security \
    theorem), with loss factor n - 1."

register_result "uc-dolevstrong-multiword-concrete-separations" where
  title := "Per-C threshold sharpness and query-only refutation for multi-word Dolev-Strong"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    DolevStrong.multiDSEquivTest_ucWithinCalls,
    DolevStrong.not_multiDSWord_indistinguishableWithin_ucWithinCalls_of_lt_card,
    DolevStrong.multiDSSigForgeTest_ucWithinCalls,
    DolevStrong.not_multiDSWordOfEUFCMA_indistinguishableWithin_ucWithinCalls
  ]
  review := .recorded
  scope := "Library-original concrete separations against ucWithinCalls in the unbounded-local-\
    computation UC port model. For each corrupted set C with t < C.card, C.card + 2 <= n, \
    0 < cap k, and (t + 1) * (n - C.card + 1) + 5 <= qZ, multiDSEquivTest breaks \
    multiDSWordProtocol against every simulator on tests with test.corrupted = C and \
    ucWithinCalls (even at msgCap k = 0). At n = 2, t = 1 with 0 < cap k, 1 <= msgCap k, and \
    10 <= qZ, multiDSSigForgeTest refutes ucWithinCalls for multiDSWordProtocolOfEUFCMA for every \
    WordSignatureScheme and every simulator (forging uses classical choice over S.keyGen/S.sign \
    supports, not a PPT algorithm)."
