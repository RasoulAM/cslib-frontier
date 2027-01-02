/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AGMOneMore

/-!
# Collected results: algebraic One-More Gap Diffie-Hellman in the Algebraic Group Model
-/

register_result "agm-one-more-gap-dh" where
  title := "Algebraic One-More Gap Diffie-Hellman: bridge from OneMoreGapDH, converse to \
    DiscreteLog, fixed-group refutation, and sharpness of the one-more threshold"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
  Cslib.Crypto.Models.AGM.evalLinearRep_agmUnitRep,
  Cslib.Crypto.Models.AGM.isValidWordAlgebraicRep_agmUnitRep,
  Cslib.Crypto.Models.AGM.map_agmOneMoreGapDHOracle_toStd,
  Cslib.Crypto.Models.AGM.runWith_agmOneMoreGapDHOracle_queryOMChallenge,
  Cslib.Crypto.Models.AGM.runWith_agmOneMoreGapDHOracle_queryOMDHEval,
  Cslib.Crypto.Models.AGM.agmOneMoreGapDHAccept_eq_true_iff,
  Cslib.Crypto.Models.AGM.oneMoreGapDHAccept_of_agmOneMoreGapDHAccept,
  Cslib.Crypto.Models.AGM.isOraclePPTOn_strip,
  Cslib.Crypto.Models.AGM.oneMoreGapDHExperiment_strip,
  Cslib.Crypto.Models.AGM.succProbability_agmOneMoreGapDHGame_le_oneMoreGapDHAdvantage,
  Cslib.Crypto.Models.AGM.agmOneMoreGapDHExperiment_eq_of_algebraic,
  Cslib.Crypto.Models.AGM.isOraclePPTOn_dlToAGMOneMoreGapDH,
  Cslib.Crypto.Models.AGM.succProbability_discreteLogGame_le_agmOneMoreGapDHGame,
  Cslib.Crypto.Models.AGM.isOraclePPTOn_agmOneMoreGapDHGuessZero,
  Cslib.Crypto.Models.AGM.succProbability_agmOneMoreGapDHGame_guessZero,
  Cslib.Crypto.Models.AGM.succProbability_agmOneMoreGapDHGame_guessZero_const,
  Cslib.Crypto.Models.AGM.not_agmOneMoreGapDH_const,
  Cslib.Crypto.Models.AGM.agmOneMoreGapDHEcho_spec,
  Cslib.Crypto.Models.AGM.isOraclePPTOn_agmOneMoreGapDHEcho,
  Cslib.Crypto.Models.AGM.succProbability_agmOneMoreGapDHGame_echo
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []), Part of #24600. \
    AGMOneMoreGapDH restricts the interactive word-level OneMoreGapDH game over a \
    DecodablePrimeOrderGroupFamily (OneMoreGapDH.lean) to algebraic adversaries: the oracle \
    channels and replies are unchanged, and the adversary must also output a coefficient vector \
    for every dhEval query word (over g, pk and the view at query time) and for every claimed \
    word (over g, pk and the final view), checked with IsValidWordAlgebraicRep from AGM.lean. \
    DDH query inputs need no representation, and deferring dhEval representations to the final \
    output (rather than supplying them inline with each query) is a relaxation that only helps \
    the adversary. Proved (registered unconditionally here): the \
    algebraic advantage is at most the OneMoreGapDH advantage of the stripped adversary; every \
    discrete-logarithm adversary lifts to a strict oracle-PPT algebraic adversary with one \
    challenge and zero evaluations and at least the same success probability; the algebraic \
    zero-key guesser has exactly the advantage of the OneMoreGapDH zero-key guesser (the \
    expected inverse group order), so no fixed group satisfies AGMOneMoreGapDH; and the strict \
    oracle-PPT k-query echo adversary answers k challenges with valid representations on every \
    run but has one-more advantage 0. The three asymptotic consequences resting on the novel \
    assumptions OneMoreGapDH and AGMOneMoreGapDH (agmOneMoreGapDH_of_oneMoreGapDH, \
    discreteLog_of_agmOneMoreGapDH, AGMOneMoreGapDH.negligible_oneMoreGapDHAdvantage_guessZero) \
    remain in CslibFrontier/Crypto/Models/AGMOneMore.lean and are omitted from this results \
    entry. No reduction of AGMOneMoreGapDH to DiscreteLog, q-DLOG or q-SDH is claimed, and the \
    standard-model OneMoreGapDH assumption is not proved."
