/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerGame.NoSignalingRepetition
import CslibFrontier.Computability.PCP.ParallelRepetition.Recursion
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling

/-!
# Collected results: two-player no-signaling parallel repetition

## References

* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner.
-/

register_result "holenstein-2player-nosignaling-parallel-repetition" where
  title := "Holenstein two-player no-signaling parallel repetition theorem"
  topic := "nonlocal games"
  sources := [{ paper := Holenstein2009,
    theorem := "Lemma 2.1 eq. (2.4), Lemma 8.6, Theorem 9.3, and Lemmas 9.4-9.6",
    locator := "Theory of Computing 5(8), pp. 141-172 (2009), Section 2.1 p. 145, Section 8 \
      p. 161, and Section 9 pp. 164-166" }]
  theorems := [Cslib.PCP.KPlayerGame.noSignalingValue_pow_le,
    Cslib.PCP.KPlayerGame.noSignalingWinProb_pow_le]
  corollaries := [Cslib.Probability.PMF.exists_marginal_adjust_fst,
    Cslib.PCP.KPlayerGame.exists_noSignaling_round,
    Cslib.PCP.KPlayerGame.exists_powWinProbOn_insert_le_noSignaling,
    Cslib.PCP.ParallelRepetition.noSignaling_le_pow_of_step,
    Cslib.PCP.KPlayerGame.noSignalingValue_pow_le_of_le]
  review := .recorded
  scope := "Answer-size-independent bound (G.pow n).noSignalingValue <= \
    (1 - (1 - G.noSignalingValue)^2 / 1000)^n for every finite 2-player game G and n : Nat \
    (applying directly to ofTwoProverGame via KPlayerXORGame.twoPlayerAlph_finite)."
