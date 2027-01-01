/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerGame.NoSignalingRepetition
import CslibFrontier.Computability.PCP.KPlayerGame.NoSignalingCounterexample
import CslibFrontier.Computability.PCP.ParallelRepetition.Recursion
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling

/-!
# Collected results: no-signaling parallel repetition and multiplayer counterexamples

## References

* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner.
-/

register_result "holenstein-2player-nosignaling-parallel-repetition" where
  title := "Holenstein two-player no-signaling parallel repetition theorem"
  topic := "nonlocal games"
  sources := [{ paper := Holenstein2009,
    theorem := "Lemma 2.1 eq. (2.4), Theorem 9.3, and Lemmas 9.4-9.6",
    locator := "Theory of Computing 5(8), pp. 141-172 (2009), Section 2.1 p. 145 and \
      Section 9 pp. 164-166" }]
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
    (applying directly to ofTwoProverGame via KPlayerXORGame.twoPlayerAlph_finite). \
    The proof uses a variant of Holenstein’s Lemma 8.6 (Section 8, p. 161). The Lean recurrence \
    uses the natural logarithm, coefficient C with C² ≤ 50 and fixed denominator 1000. The \
    general lemma, with arbitrary c > 5 under the square root and denominator 10c in the \
    conclusion, remains outside this entry’s coverage."

register_result "holmgren-yang-anticorrelation-separation" where
  title := "Holmgren-Yang k-player anti-correlation no-signaling vs honest-referee separation"
  topic := "nonlocal games"
  sources := [{ paper := HolmgrenYang2019,
    theorem := "Section 1.2.1 (3-player extension) and Section 4 Proposition 4.1 / Definition 4.2",
    locator := "ECCC Technical Report TR18-121 (2018, 25 pp.), Section 1.2.1 pp. 4-6 and \
      Section 4 pp. 10-11" }]
  theorems := [Cslib.PCP.KPlayerGame.honestRefereeNSValue_antiCorrelationGame,
    Cslib.PCP.KPlayerGame.subNoSignalingValue_antiCorrelationGame,
    Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame,
    Cslib.PCP.KPlayerGame.one_third_mul_honestRefereeNSValue_le_noSignalingValue]
  corollaries := [Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame_lt_one,
    Cslib.PCP.KPlayerGame.one_third_le_noSignalingValue_pow_antiCorrelationGame_three]
  review := .recorded
  scope := "Information-theoretic model (no computational bound): full no-signaling constrains \
    all queries, honest-referee constrains supported queries, and sub-no-signaling uses \
    subprobabilities with coalition majorants. The game antiCorrelationGame k uniformly omits one \
    player (fixing that player's unused answer preserves value). Proposition 4.1 states strict \
    separation for k >= 3 and proves the upper bound <= 2 / k; exact equality = 2 / k and k = 2 \
    are Lean extensions using the existing classical lower bound value_antiCorrelationGame. \
    Section 1.2.1 (pp. 4-6) is formalized as the value inequality \
    (1 / 3) * G.honestRefereeNSValue <= G.noSignalingValue specialized to deterministic \
    acceptance (the source proves pointwise domination in finite games with [0, 1]-valued \
    payoffs)."

register_result "holmgren-yang-3player-nosignaling-counterexample" where
  title := "Holmgren-Yang three-player non-decaying no-signaling parallel repetition counterexample"
  topic := "nonlocal games"
  sources := [{ paper := HolmgrenYang2019,
    theorem := "Proposition 6.1 and Construction 6.2",
    locator := "ECCC Technical Report TR18-121 (2018, 25 pp.), Section 6.1, pp. 20-21" }]
  theorems := [Cslib.PCP.KPlayerGame.noSignalingValue_pow_antiCorrelationGame_three,
    Cslib.PCP.KPlayerGame.two_thirds_le_noSignalingWinProb_antiCorrelationGame_three_pow]
  corollaries := [Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame_three]
  review := .recorded
  scope := "Full no-signaling (all queries constrained, no computational bound) on \
    antiCorrelationGame 3 (uniformly omitting one player, deterministic acceptance). Proposition \
    6.1 and Construction 6.2 start on printed p. 20 with the proof continuing on p. 21; \
    Construction 6.2 samples one shared random tag across rounds and fresh draws within each \
    round, including for off-support inputs, proving exact \
    ((antiCorrelationGame 3).pow n).noSignalingValue = 2 / 3 for every n >= 1."

register_result "holmgren-yang-kplayer-nosignaling-counterexample" where
  title := "Holmgren-Yang non-decaying k-player no-signaling games for all k >= 3"
  topic := "nonlocal games"
  sources := [{ paper := HolmgrenYang2019,
    theorem := "Section 6 Theorem 4 and Section 6.2 Definition 6.3 and Proposition 6.4",
    locator := "ECCC Technical Report TR18-121 (2018, 25 pp.), Section 6 p. 20 and \
      Section 6.2 pp. 21-23" }]
  theorems := [Cslib.PCP.KPlayerGame.noSignalingValue_pow_nonDecayingNoSignalingGame,
    Cslib.PCP.KPlayerGame.exists_nonDecaying_noSignaling_game]
  corollaries := [Cslib.PCP.KPlayerGame.noSignalingValue_tensor,
    Cslib.PCP.KPlayerGame.noSignalingValue_distributedPow,
    Cslib.PCP.KPlayerGame.noSignalingValue_pow_nonDecayingNoSignalingGame_lt_one]
  review := .recorded
  scope := "Full no-signaling (all queries constrained, no computational bound): Theorem 4 picks \
    one k-player game nonDecayingNoSignalingGame k for each k >= 3 before quantifying over \
    n >= 1, giving exact ((nonDecayingNoSignalingGame k).pow n).noSignalingValue = \
    (2 / 3) ^ (k / 3) < 1 matching the (2 / 3)^floor(k/3) formula on printed p. 20 in Section 6. \
    Proven via Section 6.2 (Definition 6.3 and Proposition 6.4, pp. 21-23) distributed repetition \
    (disclosed with deterministic acceptance and common alphabets) of antiCorrelationGame 3 with \
    k % 3 dummy players."
