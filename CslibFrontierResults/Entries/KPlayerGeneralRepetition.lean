/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerGame.PlayerCloning
import CslibFrontier.Computability.PCP.KPlayerGame.GeneralRepetition

/-!
# Collected results: Player cloning and exponential parallel repetition for `k`-player games

## References

* [K. Mittal, *Exponential Parallel Repetition for All Multiplayer Games: An Exposition*,
  ECCC TR26-372 (2026), unrefereed preprint exposing a proof by Gemini (2026)][Mittal2026]
* [J. Holmgren and L. Yang, *The Parallel Repetition of Non-Signaling Games: Counterexamples and
  a Dichotomy*, ECCC TR18-121 / STOC 2019][HolmgrenYang2019]
* Original `cslib-frontier` result-registry tooling (`CslibFrontierResults.Registry`, Apache-2.0)
  by Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "mittal-kplayer-general-parallel-repetition" where
  title := "Exponential parallel repetition for all finite k-player games via player cloning"
  topic := "nonlocal games"
  sources := [
    { paper := Mittal2026,
      theorem := "Theorem 1.1, Proposition 3.3, and Lemmas 3.2, 3.5, 3.6, and 3.8",
      locator := "arXiv:2612.19512v1, §§1, 3.1-3.3; ECCC TR26-372 (2026), Sections 1 and 3.1-3.3 \
        (unrefereed preprint exposing a proof by Gemini, 2026)" }
  ]
  theorems := [
    Cslib.PCP.KPlayerGame.exists_exp_decay_of_value_lt_one,
    Cslib.PCP.KPlayerGame.tendsto_value_pow_zero_of_value_lt_one,
    Cslib.PCP.KPlayerGame.isRefutable_of_value_lt_one,
    Cslib.PCP.KPlayerGame.isRefutable_iff_value_lt_one
  ]
  corollaries := [
    Cslib.PCP.KPlayerGame.hasNoConsistentWin_drop_pair,
    Cslib.PCP.KPlayerGame.CloningTransform.agree_gridTransform_iff,
    Cslib.PCP.KPlayerGame.CloningTransform.agree_gridTransform_iff_axisLine,
    Cslib.PCP.KPlayerGame.coordExt_mem_support,
    Cslib.PCP.KPlayerGame.accepts_combLine_of_accepts_coordExt,
    Cslib.PCP.KPlayerGame.exists_exp_decay_of_isRefutable,
    Cslib.PCP.KPlayerGame.value_pow_le_exp_of_unsat_apply,
    Cslib.PCP.KPlayerGame.pow_value_le_value_clone,
    Cslib.PCP.KPlayerGame.mem_support_clone_iff,
    Cslib.PCP.KPlayerGame.clone_pow_eq_pow_clone,
    Cslib.PCP.KPlayerGame.value_clone_pow
  ]
  review := .recorded
  reviewNote := "AI-audited only (not human-reviewed). Prepared with assistance from Gemini. \
    Formalizes the unrefereed ECCC TR26-372 preprint (Mittal2026, exposing a proof by Gemini, \
    2026)."
  scope := "Unconditionally proves exponential parallel repetition for all finite k-player \
    nonlocal games G : KPlayerGame P Q A with [Finite P] [∀ i, Finite (Q i)] [∀ i, Finite (A i)] \
    and G.value < 1, including the k = 0, k = 1, and empty answer alphabet boundaries: there \
    exists c > 0 depending only on G such that (G.pow n).value <= Real.exp (-c * n) for all \
    n : Nat, and (G.pow n).value -> 0 as n -> infinity. Follows the player-cloning and \
    refutability proof from the unrefereed ECCC TR26-372 preprint (Mittal2026, exposing a proof \
    by Gemini, 2026), instantiating Hales-Jewett via Shelah's primitive-recursive bound \
    (Cslib.Combinatorics.RamseyAdditive.hales_jewett_combLine). The decay rate c > 0 is \
    existential (arising from the finite cloning refutation via iterated Hales-Jewett)."

register_result "mittal-anticorrelation-three-cloning-decay" where
  title := "Explicit exponential parallel repetition for the 3-player anti-correlation game via \
    player cloning"
  topic := "nonlocal games"
  sources := [
    { paper := Mittal2026,
      theorem := "Appendix A, Proposition A.2",
      locator := "arXiv:2612.19512v1, Appendix A (Definition A.1, Proposition A.2, Figure 1); \
        ECCC TR26-372 (2026), Appendix A (unrefereed preprint exposing a proof by Gemini, 2026)" },
    { paper := HolmgrenYang2019,
      theorem := "Section 4, 3-player anti-correlation game",
      locator := "ECCC TR18-121 (2018), Section 4" }
  ]
  theorems := [
    Cslib.PCP.KPlayerGame.value_pow_antiCorrelationGame_three_le_exp,
    Cslib.PCP.KPlayerGame.isRefutable_antiCorrelationGame_three
  ]
  corollaries := [
    Cslib.PCP.KPlayerGame.value_lt_one_of_isRefutable
  ]
  review := .recorded
  reviewNote := "AI-audited only (not human-reviewed). Prepared with assistance from Gemini. \
    Formalizes the explicit 3-step L = 2 cloning refutation from the unrefereed ECCC TR26-372 \
    preprint (Mittal2026, Appendix A, Proposition A.2, exposing a proof by Gemini, 2026) on the \
    3-player anti-correlation game of HolmgrenYang2019."
  scope := "Constructs an explicit 3-step L = 2 player-cloning refutation of antiCorrelationGame \
    3 with T = 8 copies and an unsatisfiable supported query of exact probability 1 / 27, \
    proving ((antiCorrelationGame 3).pow n).value <= Real.exp (-(n : Real) / 216) for all \
    n : Nat. Lean's antiCorrelationGame 3 adopts Holmgren-Yang Definition 4.2's question \
    convention (false to the excluded player, true to the other two, answers in Fin 2), which \
    matches Mittal's Appendix A, Definition A.1 by negating each question bit and identifying \
    Fin 2 ≃ Bool (matching CslibFrontier/Computability/PCP/KPlayerGame/Bridges.lean)."
