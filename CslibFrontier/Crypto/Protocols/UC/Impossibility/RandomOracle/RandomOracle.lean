/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.IdealWorld
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RealWorld
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible

/-!
# Plain-Model Unauthenticated-Network Impossibility for Ideal Local Random Oracle (`fro`)

This module proves original concrete quantitative trade-offs and statistical call-bounded UC
impossibility theorems at `C = empty` (both parties `0` and `1` honest) for any plain-model
unauthenticated-network protocol `TwoPartyPlainProtocol` (`TwoPartyPlain.lean`) targeting
`fro 2 sample` or `froDyadic 2 Query bits`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`).

## Split-view consistency vs. unpredictability trade-off

Combining the exact real-world execution laws (`RealWorld.lean`) and exact ideal-world laws
against `fro 2 sample` (`IdealWorld.lean`) for `splitViewROEnv` and `predictROEnv` eliminates
`splitAgreeProb P` exactly (with no completeness assumption on `P`), yielding
`1 - pMax <= adv(splitViewROEnv) + adv(predictROEnv)` for every plain-model protocol `P` and every
unbounded simulator `S` (`one_sub_le_advantage_splitViewROEnv_add_predictROEnv`).

For the concrete and asymptotic UC impossibility headlines (`not_emulatesDummyWithin_fro`,
`not_realizesWithin_fro`, `not_realizes_fro`, `not_realizes_froDyadic`), the zero-coin 2-query
`directSplitROEnv` and 1-query classical-mode `guessROEnv` eliminate all protocol call-budget
hypotheses on `P` and tighten the environment query budgets to `2` and `1`. In particular,
`froDyadic 2 Query bits` cannot be UC-realized whenever `1 <= bits kappa` infinitely often
(`not_realizes_froDyadic`, which is sharp since its negation `bits kappa = 0` eventually makes
`froDyadic` eventually deterministic and constant `0`).

## Honest scope and model boundaries

- `EmulatesDummyWithin`, `RealizesWithin`, and `Realizes` are statistical, call-bounded notions:
  local computation is unbounded, `Environment.PolyBounded` counts private samples plus external
  queries, and `TypedPush` counts only external queries.
- The 6 headline impossibilities require no call-budget hypotheses on `P` (using 2-query
  `directSplitROEnv` and 1-query classical-mode `guessROEnv`). The constructive environments
  `splitViewROEnv`/`predictROEnv` are preserved for the explicit trade-off
  `one_sub_le_advantage_splitViewROEnv_add_predictROEnv` (and carry over conceptually to
  computational UC whenever `P` is PPT; only the statistical call-bounded theorem is formalized).
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `TwoPartyPlainProtocol.toProtocol` uses independent per-party initializers, `O(1)` pair state,
  and never overwrites an honest party's local I/O output.
- Closed non-vacuous `private example` witnesses instantiate an honest-relaying uniform protocol,
  `constZeroROProtocol`, a rejecting protocol, `halfConstROProtocol` (`0 < 1/4 < 1`), and a
  two-phase random-mask handshake protocol with non-trivial `recv0`.

## Main results

* `Cslib.Crypto.Protocols.UC.RO.one_sub_le_advantage_splitViewROEnv_add_predictROEnv`:
  completeness-free quantitative consistency-vs-unpredictability trade-off
  `1 - pMax <= adv(splitViewROEnv) + adv(predictROEnv)`.
* `Cslib.Crypto.Protocols.UC.RO.not_emulatesDummyWithin_fro`, `not_realizesWithin_fro`,
  `not_realizes_fro`, `not_realizes_froDyadic`: concrete single-`kappa` and asymptotic statistical
  UC impossibility theorems against `fro 2 sample` and `froDyadic 2 Query bits` with no
  `P`-call-budget hypotheses.
* `Cslib.Crypto.Protocols.UC.RO.dyadicSample_eval_toNNReal_le`,
  `not_negligible_one_sub_inv_two_pow`: shared `froDyadic` point-mass and non-negligibility lemmas
  reused by `TypedPush.lean`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework, static
  corruptions, and plain-model unauthenticated-network setup limitations.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background context on ideal random-oracle setup in UC.
-/

namespace Cslib.Crypto.Protocols.UC.RO

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Quantitative consistency-vs-unpredictability trade-off and UC impossibility -/

private theorem advantage_splitViewROEnv_eq_splitDisagreeProb {Query Value S0 S1 Msg : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) :
    advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (splitViewROEnv P preSched midSched q) κ z =
      splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ) := by
  rw [advantage, eval_exec_real_splitViewROEnv, eval_exec_fro_splitViewROEnv_eq_pure_false,
    Game.advantage_pure_false, splitDisagreeProb]

/-- **Concrete quantitative consistency-vs-unpredictability trade-off**: for every plain-model
unauthenticated-network protocol `P` (with no completeness assumption), every unbounded simulator
`S`, and any upper bound `pMax` on the point masses of `(sample kappa (q kappa)).eval`, the sum
of distinguishing advantages of `splitViewROEnv` and `predictROEnv` against `fro 2 sample` at
`C = empty` is at least `1 - pMax`. -/
public theorem one_sub_le_advantage_splitViewROEnv_add_predictROEnv {Query Value S0 S1 Msg : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) {pMax : ℝ≥0} (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    1 - pMax ≤
      advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (splitViewROEnv P preSched midSched q) κ z +
      advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (predictROEnv P preSched midSched q) κ z := by
  have hsplit := advantage_splitViewROEnv_eq_splitDisagreeProb sample P preSched midSched q S κ z
  have hpred : splitAgreeProb P κ (preSched κ) (midSched κ) (q κ) ≤
      pMax + advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (predictROEnv P preSched midSched q) κ z := by
    have htri := Game.succProbability_le_add_of_advantage_le
      (g₀ := (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (predictROEnv P preSched midSched q) κ z).eval)
      (g₁ := (exec (fro 2 sample).toProtocol S ∅
        (predictROEnv P preSched midSched q) κ z).eval)
      (B := advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (predictROEnv P preSched midSched q) κ z) le_rfl
    rw [eval_exec_real_predictROEnv] at htri
    exact htri.trans (add_le_add
      (succProbability_exec_fro_predictROEnv_le sample P preSched midSched q S κ z hpMax) le_rfl)
  refine tsub_le_iff_right.mpr ?_
  calc
    (1 : ℝ≥0) = splitAgreeProb P κ (preSched κ) (midSched κ) (q κ) +
        splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ) :=
      (splitAgreeProb_add_splitDisagreeProb P κ (preSched κ) (midSched κ) (q κ)).symm
    _ ≤ (pMax + advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (predictROEnv P preSched midSched q) κ z) +
        advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (splitViewROEnv P preSched midSched q) κ z :=
      add_le_add hpred hsplit.ge
    _ = advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (splitViewROEnv P preSched midSched q) κ z +
        advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (predictROEnv P preSched midSched q) κ z + pMax := by ring

private theorem one_sub_le_advantage_directSplit_add_guess {Query Value S0 S1 Msg : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Value] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q : ℕ → Query)
    (S : ExecAdversary 2 Query Value Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)))
    (κ : ℕ) (z : List Bool) {pMax : ℝ≥0} (hpMax : ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax) :
    1 - pMax ≤
      advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (directSplitROEnv q) κ z +
      advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (guessROEnv q (party0OutMode P q)) κ z := by
  have hsplit : advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
      (directSplitROEnv q) κ z = splitDisagreeProb P κ [] [] (q κ) := by
    rw [advantage, eval_exec_real_directSplitROEnv, eval_exec_fro_directSplitROEnv_eq_pure_false,
      Game.advantage_pure_false, splitDisagreeProb]
  have hguess : splitAgreeProb P κ [] [] (q κ) ≤
      pMax + advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (guessROEnv q (party0OutMode P q)) κ z := by
    have htri := Game.succProbability_le_add_of_advantage_le
      (g₀ := (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (guessROEnv q (party0OutMode P q)) κ z).eval)
      (g₁ := (exec (fro 2 sample).toProtocol S ∅
        (guessROEnv q (party0OutMode P q)) κ z).eval)
      (B := advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
        (guessROEnv q (party0OutMode P q)) κ z) le_rfl
    have hmode : splitAgreeProb P κ [] [] (q κ) ≤
        Game.succProbability
          (exec P.toProtocol (dummyAdversary 2 _ _) ∅
            (guessROEnv q (party0OutMode P q)) κ z).eval := by
      rw [splitAgreeProb, splitAgreeGame]
      exact succProbability_optionAgree_le_of_forall_le (party0Out P κ [] (q κ))
        (party1Out P κ [] [] (q κ)) _ fun v =>
        (succProbability_party0Out_eq_some_le_mode P q κ v).trans_eq <|
          congrArg Game.succProbability (eval_exec_real_guessROEnv P q _ κ z).symm
    exact hmode.trans <|
      htri.trans (add_le_add
        (succProbability_exec_fro_guessROEnv_le sample q (party0OutMode P q) S κ z hpMax) le_rfl)
  refine tsub_le_iff_right.mpr ?_
  calc
    (1 : ℝ≥0) = splitAgreeProb P κ [] [] (q κ) + splitDisagreeProb P κ [] [] (q κ) :=
      (splitAgreeProb_add_splitDisagreeProb P κ [] [] (q κ)).symm
    _ ≤ (pMax + advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (guessROEnv q (party0OutMode P q)) κ z) +
        advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (directSplitROEnv q) κ z :=
      add_le_add hguess hsplit.ge
    _ = advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (directSplitROEnv q) κ z +
        advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
          (guessROEnv q (party0OutMode P q)) κ z + pMax := by ring

/-- Concrete statistical impossibility against the dummy adversary for `P.toProtocol` realizing
`fro 2 sample` at a single security parameter `kappa` (no call-budget hypotheses on `P`). -/
public theorem not_emulatesDummyWithin_fro {Query Value S0 S1 Msg : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q0 : Query) (pD qSplit qPred : Polynomial ℕ)
    (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {pMax : ℝ≥0}
    (hqSplit : 2 ≤ qSplit.eval κ) (hqPred : 1 ≤ qPred.eval κ)
    (hpMax : ∀ y, ((sample κ q0).eval y).toNNReal ≤ pMax)
    (hgap : err qSplit κ + err qPred κ + pMax < 1) :
    ¬ EmulatesDummyWithin P.toProtocol (fro 2 sample).toProtocol pD err := by
  classical
  rintro ⟨S, _, hadv⟩
  let ZSplit : Environment 2 Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z => if κ' = κ then directSplitROEnv (fun _ => q0) κ' z else pure false
  let ZPred : Environment 2 Query Value
      (RoutedNetQ 2 Query (TwoPartyPlainNetQ Msg)) (RoutedNetR Value (Option Msg)) :=
    fun κ' z =>
      if κ' = κ then guessROEnv (fun _ => q0) (party0OutMode P (fun _ => q0)) κ' z else pure false
  have hZSplit : ZSplit.PolyBounded qSplit := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [ZSplit, ↓reduceIte] using
        (isQueryBounded_directSplitROEnv (Value := Value) (Msg := Msg) (fun _ => q0) κ' z').mono
          hqSplit
    · simp only [ZSplit, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hZPred : ZPred.PolyBounded qPred := fun κ' z' => by
    by_cases hκ : κ' = κ
    · subst hκ
      simpa only [ZPred, ↓reduceIte] using
        (isQueryBounded_guessROEnv (Msg := Msg) (fun _ => q0)
          (party0OutMode P (fun _ => q0)) κ' z').mono hqPred
    · simp only [ZPred, hκ, ↓reduceIte]
      exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  have hle1 : advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
      (directSplitROEnv (fun _ => q0)) κ [] ≤ err qSplit κ := by
    simpa only [ZSplit, advantage, exec, ↓reduceIte] using hadv ∅ ZSplit qSplit hZSplit κ []
  have hle2 : advantage P.toProtocol (fro 2 sample).toProtocol (dummyAdversary 2 _ _) S ∅
      (guessROEnv (fun _ => q0) (party0OutMode P (fun _ => q0))) κ [] ≤ err qPred κ := by
    simpa only [ZPred, advantage, exec, ↓reduceIte] using hadv ∅ ZPred qPred hZPred κ []
  have htr := tsub_le_iff_right.mp
    (one_sub_le_advantage_directSplit_add_guess sample P (fun _ => q0) S κ [] hpMax)
  exact not_lt_of_ge (htr.trans (add_le_add (add_le_add hle1 hle2) le_rfl)) hgap

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `P.toProtocol` realizing
`fro 2 sample` (no call-budget hypotheses on `P`). -/
public theorem not_realizesWithin_fro {Query Value S0 S1 Msg : Type} [BEq Query]
    [LawfulBEq Query] (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q0 : Query) (g qSplit qPred : Polynomial ℕ)
    (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ) {pMax : ℝ≥0}
    (hqSplit : 2 ≤ qSplit.eval κ) (hqPred : 1 ≤ qPred.eval κ)
    (hpMax : ∀ y, ((sample κ q0).eval y).toNNReal ≤ pMax)
    (hgap : err 1 qSplit κ + err 1 qPred κ + pMax < 1) :
    ¬ RealizesWithin P.toProtocol (fro 2 sample) g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fro sample P q0 pD qSplit qPred (err 1) κ hqSplit hqPred hpMax hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `P.toProtocol` realizing
`fro 2 sample`: no plain-model unauthenticated-network protocol can statistically UC-realize
`fro 2 sample` whenever `fun kappa => 1 - pMax kappa` is non-negligible. -/
public theorem not_realizes_fro {Query Value S0 S1 Msg : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value)
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q : ℕ → Query)
    (pMax : ℕ → ℝ≥0)
    (hpMax : ∀ᶠ κ in Filter.atTop, ∀ y, ((sample κ (q κ)).eval y).toNNReal ≤ pMax κ)
    (hnonneg : ¬ Negligible (fun κ => 1 - pMax κ)) :
    ¬ Realizes P.toProtocol (fro 2 sample) := by
  classical
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν, hadv⟩ := hsim (2 : Polynomial ℕ)
  have hqS : (directSplitROEnv (Value := Value) (Msg := Msg) q).PolyBounded (2 : Polynomial ℕ) :=
    fun κ z => by
      simpa only [Polynomial.eval_ofNat] using
        isQueryBounded_directSplitROEnv (Value := Value) (Msg := Msg) q κ z
  have hqG : (guessROEnv (Msg := Msg) q (party0OutMode P q)).PolyBounded (2 : Polynomial ℕ) :=
    fun κ z => (isQueryBounded_guessROEnv (Msg := Msg) q (party0OutMode P q) κ z).mono (by simp)
  have hle : (fun κ => 1 - pMax κ) ≤ᶠ[Filter.atTop] (fun κ => ν κ + ν κ) := by
    filter_upwards [hpMax] with κ hpm
    exact (one_sub_le_advantage_directSplit_add_guess sample P q S κ [] hpm).trans
      (add_le_add (hadv ∅ _ hqS κ []) (hadv ∅ _ hqG κ []))
  exact hnonneg (by negligible eventually hle)

/-! ### Shared `froDyadic` helpers and sharp `froDyadic` impossibility -/

/-- Point-mass upper bound `((dyadicSample bits kappa).eval y).toNNReal <=
(2 ^ bits kappa)^(-1)`. -/
public theorem dyadicSample_eval_toNNReal_le (bits : ℕ → ℕ) (κ y : ℕ) :
    ((dyadicSample bits κ).eval y).toNNReal ≤ ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
  ennreal_to_nnreal using eval_dyadicSample_le bits κ y

/-- Whenever `1 <= bits kappa` infinitely often, `fun kappa => 1 - (2 ^ bits kappa)^(-1)` is not
negligible. -/
public theorem not_negligible_one_sub_inv_two_pow (bits : ℕ → ℕ)
    (hbits : ∃ᶠ κ in Filter.atTop, 1 ≤ bits κ) :
    ¬ Negligible (fun κ => 1 - ((2 : ℝ≥0) ^ bits κ)⁻¹) := by
  intro hneg
  have hsmall : ∀ᶠ κ in Filter.atTop, 1 - ((2 : ℝ≥0) ^ bits κ)⁻¹ < (1 / 2 : ℝ≥0) := by
    simpa only [pow_zero, one_mul] using
      (hneg 0).eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 2)
  obtain ⟨κ, hκ, hlt⟩ := (hbits.and_eventually hsmall).exists
  have hpow : (2 : ℝ≥0) ≤ (2 : ℝ≥0) ^ bits κ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hκ
  have hinv : ((2 : ℝ≥0) ^ bits κ)⁻¹ ≤ (1 / 2 : ℝ≥0) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) hpow
  have hge : (1 / 2 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0) ^ bits κ)⁻¹ := by
    refine le_tsub_of_add_le_left ?_
    have hadd : ((2 : ℝ≥0) ^ bits κ)⁻¹ + (1 / 2 : ℝ≥0) ≤ 1 / 2 + 1 / 2 :=
      add_le_add hinv le_rfl
    simpa only [add_halves] using hadd
  exact not_lt_of_ge hge hlt

/-- Sharp asymptotic statistical UC impossibility for `froDyadic 2 Query bits`: no plain-model
unauthenticated-network protocol statistically UC-realizes `froDyadic 2 Query bits` whenever
`1 <= bits kappa` infinitely often (exact negation `bits kappa = 0` eventually makes `froDyadic`
eventually deterministic and constant `0`). -/
public theorem not_realizes_froDyadic {Query S0 S1 Msg : Type} [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (P : TwoPartyPlainProtocol Query ℕ S0 S1 Msg) (q : ℕ → Query)
    (hbits : ∃ᶠ κ in Filter.atTop, 1 ≤ bits κ) :
    ¬ Realizes P.toProtocol (froDyadic 2 Query bits) :=
  not_realizes_fro (fun κ _ => dyadicSample bits κ) P q (fun κ => ((2 : ℝ≥0) ^ bits κ)⁻¹)
    (Filter.Eventually.of_forall fun κ y => dyadicSample_eval_toNNReal_le bits κ y)
    (not_negligible_one_sub_inv_two_pow bits hbits)

/-! ### Concrete witness protocols and closed non-vacuous examples -/

/-- Constant-zero protocol (`splitAgreeProb = 1`, `splitDisagreeProb = 0`): achieves exact
equality in the `1 - pMax` trade-off with `adv(splitViewROEnv) = 0`. Reused by `TypedPush.lean`. -/
@[expose] public def constZeroROProtocol (Query : Type) :
    TwoPartyPlainProtocol Query ℕ Unit Unit Unit where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ _ _ := pure (some 0, ())
  onInput1 _ _ _ := pure (some 0, ())
  send0 _ _ := pure (none, ())
  recv0 _ _ _ := pure ()
  send1 _ _ := pure (none, ())
  recv1 _ _ _ := pure ()

/-- Fractional coin-flip protocol (`0 < splitAgreeProb = 1/4 < 1`). Reused by `TypedPush.lean`. -/
@[expose] public noncomputable def halfConstROProtocol (Query : Type) :
    TwoPartyPlainProtocol Query ℕ Unit Unit Unit where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ _ _ := do
    let b ← ProbComp.uniform Bool
    pure (if b then some 0 else none, ())
  onInput1 _ _ _ := do
    let b ← ProbComp.uniform Bool
    pure (if b then some 0 else none, ())
  send0 _ _ := pure (none, ())
  recv0 _ _ _ := pure ()
  send1 _ _ := pure (none, ())
  recv1 _ _ _ := pure ()

/-- Honest-consistent uniform protocol: party `0` lazily samples `dyadicSample bits kappa` and
relays `(q, v)` to party `1`, achieving `honestAgreeProb = 1` along `([], [.toParty1])`. -/
private def relayROProtocol (Query : Type) [BEq Query] (bits : ℕ → ℕ) :
    TwoPartyPlainProtocol Query ℕ (List (Query × ℕ) × Option (Query × ℕ)) (List (Query × ℕ))
      (Query × ℕ) where
  init0 _ := pure ([], none)
  init1 _ := pure []
  onInput0 κ q s :=
    match s.1.lookup q with
    | some v => pure (some v, (s.1, some (q, v)))
    | none => do
      let v ← dyadicSample bits κ
      pure (some v, ((q, v) :: s.1, some (q, v)))
  onInput1 κ q s :=
    match s.lookup q with
    | some v => pure (some v, s)
    | none => do
      let v ← dyadicSample bits κ
      pure (some v, (q, v) :: s)
  send0 _ s := pure (s.2, (s.1, none))
  recv0 _ _ s := pure s
  send1 _ s := pure (none, s)
  recv1 _ m s := pure (m :: s)

/-- Always-rejecting protocol (`splitAgreeProb = 0`, `splitDisagreeProb = 1`). -/
private def rejectROProtocol (Query : Type) : TwoPartyPlainProtocol Query ℕ Unit Unit Unit where
  init0 _ := pure ()
  init1 _ := pure ()
  onInput0 _ _ _ := pure (none, ())
  onInput1 _ _ _ := pure (none, ())
  send0 _ _ := pure (none, ())
  recv0 _ _ _ := pure ()
  send1 _ _ := pure (none, ())
  recv1 _ _ _ := pure ()

/-- Two-phase random-mask handshake protocol with non-trivial `recv0`, achieving
`honestAgreeProb = 1` along `preSched = [.toParty1, .toParty0]` and `midSched = [.toParty1]`. -/
private noncomputable def handshakeROProtocol (Query : Type) (bits : ℕ → ℕ) :
    TwoPartyPlainProtocol Query ℕ ((Option Bool × Bool) × Option ℕ) (Option Bool × Option ℕ)
      (Bool × Bool × ℕ) where
  init0 _ := pure ((none, false), none)
  init1 _ := pure (none, none)
  onInput0 κ _ s := do
    let v ← dyadicSample bits κ
    pure (some v, (s.1, some v))
  onInput1 κ _ s :=
    match s.2 with
    | some v => pure (some v, s)
    | none => do
      let v ← dyadicSample bits κ
      pure (some v, s)
  send0 _ s :=
    match s.1, s.2 with
    | (none, _), _ => do
      let k ← ProbComp.uniform Bool
      pure (some (false, k, 0), ((some k, false), s.2))
    | (some k, true), some v => pure (some (true, k, v), ((some k, true), none))
    | _, _ => pure (none, s)
  recv0 _ msg s :=
    if !msg.1 && s.1.1 = some msg.2.1 then pure ((s.1.1, true), s.2) else pure s
  send1 _ s :=
    match s.1 with
    | some k => pure (some (false, k, 0), s)
    | none => pure (none, s)
  recv1 _ msg s :=
    match msg.1 with
    | false => pure (some msg.2.1, s.2)
    | true => pure (s.1, if s.1 = some msg.2.1 then some msg.2.2 else none)

private theorem halfConstROProtocol_splitAgreeProb (κ : ℕ) :
    splitAgreeProb (halfConstROProtocol Unit) κ [] [] () = (1 / 4 : ℝ≥0) := by
  rw [splitAgreeProb, splitAgreeGame]
  have h : (ProbComp.eval do
      let v0? ← party0Out (halfConstROProtocol Unit) κ [] ()
      let v1? ← party1Out (halfConstROProtocol Unit) κ [] [] ()
      pure (decide (v0?.isSome ∧ v0? = v1?))) true = (4 : ℝ≥0∞)⁻¹ := by
    simp only [party0Out, party1Out, halfConstROProtocol,
      runDirectSched, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_apply, ProbComp.eval_uniform, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
    simp only [tsum_bool, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some,
      reduceCtorEq, false_and, true_and, decide_false, decide_true, PMF.pure_apply,
      mul_zero, zero_add, add_zero, mul_one]
    have h4 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one, h4]
  rw [Game.succProbability, h, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

/-- Honest execution agreement game: initialize parties `0` and `1` independently, run `preSched`,
query party `0` on `q`, run `midSched`, query party `1` on `q`, and accept iff both return the
same `some v`. -/
private noncomputable def honestAgreeGame {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) : Game :=
  ProbComp.eval do
    let s0 ← P.init0 κ
    let s1 ← P.init1 κ
    let (s0, s1) ← runDirectSched P κ preSched s0 s1
    let (v0?, s0) ← P.onInput0 κ q s0
    let (_, s1) ← runDirectSched P κ midSched s0 s1
    let (v1?, _) ← P.onInput1 κ q s1
    pure (decide (v0?.isSome ∧ v0? = v1?))

/-- Honest agreement probability of `P` along `(preSched, midSched)`. -/
private noncomputable def honestAgreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) : ℝ≥0 :=
  Game.succProbability (honestAgreeGame P κ preSched midSched q)

-- Closed witness 1: honest-relaying uniform protocol achieves `honestAgreeProb = 1` yet fails
-- `Realizes` against `froDyadic` with `bits kappa = kappa + 1`.
private example :
    (∀ κ, honestAgreeProb (relayROProtocol Unit (fun k => k + 1)) κ [] [.toParty1] () = 1) ∧
      ¬ Realizes (relayROProtocol Unit (fun k => k + 1)).toProtocol
          (froDyadic 2 Unit (fun k => k + 1)) := by
  refine ⟨fun κ => ?_, not_realizes_froDyadic (fun k => k + 1)
    (relayROProtocol Unit (fun k => k + 1)) (fun _ => ())
    (Filter.Eventually.of_forall fun κ => by omega).frequently⟩
  rw [honestAgreeProb, honestAgreeGame]
  have h : (ProbComp.eval do
      let s0 ← (relayROProtocol Unit (fun k => k + 1)).init0 κ
      let s1 ← (relayROProtocol Unit (fun k => k + 1)).init1 κ
      let (s0, s1) ← runDirectSched (relayROProtocol Unit (fun k => k + 1)) κ [] s0 s1
      let (v0?, s0) ← (relayROProtocol Unit (fun k => k + 1)).onInput0 κ () s0
      let (_, s1) ← runDirectSched (relayROProtocol Unit (fun k => k + 1)) κ [.toParty1] s0 s1
      let (v1?, _) ← (relayROProtocol Unit (fun k => k + 1)).onInput1 κ () s1
      pure (decide (v0?.isSome ∧ v0? = v1?))) = PMF.pure true := by
    simp only [relayROProtocol, runDirectSched, List.lookup_nil, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, List.lookup_cons_self,
      Option.isSome_some, true_and, decide_true]
    exact PMF.bind_const _ _
  rw [h]
  exact Game.succProbability_pure_true

-- Closed witness 2: constant-zero protocol has `splitDisagreeProb = 0`, `splitAgreeProb = 1`,
-- yet fails `Realizes` against 1-bit `froDyadic` (`bits kappa = 1`, sharp threshold).
private example :
    splitDisagreeProb (constZeroROProtocol Unit) 0 [] [] () = 0 ∧
      splitAgreeProb (constZeroROProtocol Unit) 0 [] [] () = 1 ∧
      ¬ Realizes (constZeroROProtocol Unit).toProtocol (froDyadic 2 Unit (fun _ => 1)) := by
  refine ⟨?_, ?_, not_realizes_froDyadic (fun _ => 1) (constZeroROProtocol Unit) (fun _ => ())
    (Filter.Eventually.of_forall fun _ => le_rfl).frequently⟩
  · rw [splitDisagreeProb, splitDisagreeGame]
    simp [party0Out, party1Out, constZeroROProtocol, runDirectSched,
      Game.succProbability_pure_false]
  · rw [splitAgreeProb, splitAgreeGame]
    simp [party0Out, party1Out, constZeroROProtocol, runDirectSched,
      Game.succProbability_pure_true]

-- Closed witness 3: rejecting protocol (`splitAgreeProb = 0`, `splitDisagreeProb = 1`).
private example :
    splitAgreeProb (rejectROProtocol Unit) 0 [] [] () = 0 ∧
      splitDisagreeProb (rejectROProtocol Unit) 0 [] [] () = 1 :=
  ⟨by
    rw [splitAgreeProb, splitAgreeGame]
    simp [party0Out, party1Out, rejectROProtocol, runDirectSched, Game.succProbability_pure_false],
   by
    rw [splitDisagreeProb, splitDisagreeGame]
    simp [party0Out, party1Out, rejectROProtocol, runDirectSched, Game.succProbability_pure_true]⟩

-- Closed witness 4: fractional witness (`0 < splitAgreeProb = 1/4 < 1`), refuting concrete
-- `EmulatesDummyWithin` at error `1/4` against `froDyadic` with `bits = 3` (`pMax = 1/8`).
private example :
    0 < splitAgreeProb (halfConstROProtocol Unit) 0 [] [] () ∧
      splitAgreeProb (halfConstROProtocol Unit) 0 [] [] () < 1 ∧
      ¬ EmulatesDummyWithin (halfConstROProtocol Unit).toProtocol
          (froDyadic 2 Unit (fun _ => 3)).toProtocol 0 (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by
    rw [halfConstROProtocol_splitAgreeProb]
    norm_num,
   by
    rw [halfConstROProtocol_splitAgreeProb]
    norm_num,
   not_emulatesDummyWithin_fro (fun κ _ => dyadicSample (fun _ => 3) κ)
     (halfConstROProtocol Unit) () 0 (2 : Polynomial ℕ) (1 : Polynomial ℕ)
     (fun _ _ => (1 / 4 : ℝ≥0)) 0 (pMax := (1 / 8 : ℝ≥0)) (by simp) (by simp)
     (fun y => (dyadicSample_eval_toNNReal_le (fun _ => 3) 0 y).trans (by norm_num))
     (by norm_num)⟩

-- Closed witness 5: two-phase random-mask handshake protocol with non-trivial `recv0`, achieving
-- `honestAgreeProb = 1` along `([.toParty1, .toParty0], [.toParty1])`, instantiating the
-- non-empty-schedule trade-off, and refuting `Realizes` against `froDyadic`.
private example :
    (∀ κ, honestAgreeProb (handshakeROProtocol Unit (fun k => k + 1)) κ
        [.toParty1, .toParty0] [.toParty1] () = 1) ∧
      (∀ (S : ExecAdversary 2 Unit ℕ Unit ℕ
            (RoutedNetQ 2 Unit (TwoPartyPlainNetQ (Bool × Bool × ℕ)))
            (RoutedNetR ℕ (Option (Bool × Bool × ℕ)))) (κ : ℕ) (z : List Bool),
        1 - (1 / 2 : ℝ≥0) ≤
          advantage (handshakeROProtocol Unit (fun k => k + 1)).toProtocol
            (froDyadic 2 Unit (fun k => k + 1)).toProtocol (dummyAdversary 2 _ _) S ∅
            (splitViewROEnv (handshakeROProtocol Unit (fun k => k + 1))
              (fun _ => [.toParty1, .toParty0]) (fun _ => [.toParty1]) (fun _ => ())) κ z +
          advantage (handshakeROProtocol Unit (fun k => k + 1)).toProtocol
            (froDyadic 2 Unit (fun k => k + 1)).toProtocol (dummyAdversary 2 _ _) S ∅
            (predictROEnv (handshakeROProtocol Unit (fun k => k + 1))
              (fun _ => [.toParty1, .toParty0]) (fun _ => [.toParty1]) (fun _ => ())) κ z) ∧
      ¬ Realizes (handshakeROProtocol Unit (fun k => k + 1)).toProtocol
          (froDyadic 2 Unit (fun k => k + 1)) := by
  refine ⟨fun κ => ?_, fun S κ z => ?_, not_realizes_froDyadic (fun k => k + 1)
    (handshakeROProtocol Unit (fun k => k + 1)) (fun _ => ())
    (Filter.Eventually.of_forall fun κ => by omega).frequently⟩
  · rw [honestAgreeProb, honestAgreeGame]
    have h : (ProbComp.eval do
        let s0 ← (handshakeROProtocol Unit (fun k => k + 1)).init0 κ
        let s1 ← (handshakeROProtocol Unit (fun k => k + 1)).init1 κ
        let (s0, s1) ← runDirectSched (handshakeROProtocol Unit (fun k => k + 1)) κ
          [.toParty1, .toParty0] s0 s1
        let (v0?, s0) ← (handshakeROProtocol Unit (fun k => k + 1)).onInput0 κ () s0
        let (_, s1) ← runDirectSched (handshakeROProtocol Unit (fun k => k + 1)) κ
          [.toParty1] s0 s1
        let (v1?, _) ← (handshakeROProtocol Unit (fun k => k + 1)).onInput1 κ () s1
        pure (decide (v0?.isSome ∧ v0? = v1?))) = PMF.pure true := by
      simp only [handshakeROProtocol, runDirectSched, Bool.not_false, Bool.true_and,
        decide_true, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, ↓reduceIte, Option.isSome_some, true_and]
      exact (congrArg (PMF.bind _) (funext fun _ => PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)
    rw [h]
    exact Game.succProbability_pure_true
  · refine one_sub_le_advantage_splitViewROEnv_add_predictROEnv
      (fun κ _ => dyadicSample (fun k => k + 1) κ)
      (handshakeROProtocol Unit (fun k => k + 1))
      (fun _ => [.toParty1, .toParty0]) (fun _ => [.toParty1]) (fun _ => ()) S κ z
      fun y => (dyadicSample_eval_toNNReal_le (fun k => k + 1) κ y).trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ≥0) < 2) <| by
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) (by omega : 1 ≤ κ + 1)

end Cslib.Crypto.Protocols.UC.RO
