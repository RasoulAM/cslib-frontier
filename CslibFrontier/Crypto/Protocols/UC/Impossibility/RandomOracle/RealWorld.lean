/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exact Real-World Execution Laws for Plain-Model RO Protocols

This module establishes the exact real-world execution distributions against `dummyAdversary` at
`C = empty` for `TwoPartyPlainProtocol` (`TwoPartyPlain.lean`) and the RO distinguishing
environments (`Defs.lean`), together with the classical mode `party0OutMode` of `party0Out` and
the exact complementarity identity between `splitAgreeProb` and `splitDisagreeProb`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RO.party0OutMode`: classical mode `Option Value` maximizing the
  point mass `((party0Out P kappa [] (q kappa)).eval) (some v)` (attained by finiteness of
  superlevel sets of a `PMF`).

## Main results

* `Cslib.Crypto.Protocols.UC.RO.eval_exec_real_splitViewROEnv`: exact real-world distribution law
  for `splitViewROEnv` matching `splitDisagreeGame P`.
* `Cslib.Crypto.Protocols.UC.RO.eval_exec_real_predictROEnv`: exact real-world distribution law
  for `predictROEnv` matching `splitAgreeGame P`.
* `Cslib.Crypto.Protocols.UC.RO.eval_exec_real_directSplitROEnv`: exact real-world distribution
  law for `directSplitROEnv` matching `splitDisagreeGame P kappa [] [] (q kappa)`.
* `Cslib.Crypto.Protocols.UC.RO.eval_exec_real_guessROEnv`: exact real-world distribution law
  for `guessROEnv` matching the single-value event of `party0Out P kappa [] (q kappa)`.
* `Cslib.Crypto.Protocols.UC.RO.succProbability_party0Out_eq_some_le_mode`: `ℝ≥0` optimality spec
  for `party0OutMode`.
* `Cslib.Crypto.Protocols.UC.RO.succProbability_optionAgree_le_of_forall_le`: general `Option`
  independent-draw agreement bound from a uniform upper bound on single-value point masses.
* `Cslib.Crypto.Protocols.UC.RO.splitAgreeProb_add_splitDisagreeProb`: exact identity
  `splitAgreeProb + splitDisagreeProb = 1`.
-/

namespace Cslib.Crypto.Protocols.UC.RO

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Exact real-world execution laws for constructive environments -/

private theorem eval_splitView_phase1 {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (preSched midSched : List TwoPartyRelayDir)
    (q : Query) (κ : ℕ) (s0Real : S0) (s1Real : S1) (v0? : Option Value) :
    (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
      (do
        let s0Virt ← ProbOracleComp.sample (P.init0 κ)
        let s0Virt ← runVirtual0Sched P κ preSched s0Virt
        let p ← ProbOracleComp.sample (P.onInput0 κ q s0Virt)
        let _ ← runVirtual0Sched P κ midSched p.2
        let v1? ← queryParty 1 q
        pure (decide (v0?.isNone ∨ v0? ≠ v1?)))
      (plainSt P κ s0Real s1Real))).map Prod.fst =
    (P.init0 κ).eval.bind fun s0Virt =>
      (runDirectSched P κ preSched s0Virt s1Real).eval.bind fun p =>
        (P.onInput0 κ q p.1).eval.bind fun r =>
          (runDirectSched P κ midSched r.2 p.2).eval.bind fun t =>
            (P.onInput1 κ q t.2).eval.bind fun u =>
              PMF.pure (decide (v0?.isNone ∨ v0? ≠ u.1)) := by
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun s0Virt => ?_)
  rw [runFrom_runVirtual0Sched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨s0', s1'⟩ => ?_)
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s0''⟩ => ?_)
  rw [runFrom_runVirtual0Sched, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨_, s1''⟩ => ?_)
  rw [runFrom_plain_inl]
  simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

/-- Exact real-world execution law of `splitViewROEnv` against `P.toProtocol` and `dummyAdversary`
at `C = empty`: identical to `splitDisagreeGame P`. -/
public theorem eval_exec_real_splitViewROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (splitViewROEnv P preSched midSched q) κ z).eval =
      splitDisagreeGame P κ (preSched κ) (midSched κ) (q κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainSt P κ s0 s1)) from rfl]
  simp only [splitDisagreeGame, party0Out, party1Out, splitViewROEnv, ProbComp.eval_bind,
    PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  have hinner (s1Real : S1) :
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (do
          let s1Virt ← ProbOracleComp.sample (P.init1 κ)
          let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
          let v0? ← queryParty 0 (q κ)
          let s0Virt ← ProbOracleComp.sample (P.init0 κ)
          let s0Virt ← runVirtual0Sched P κ (preSched κ) s0Virt
          let p ← ProbOracleComp.sample (P.onInput0 κ (q κ) s0Virt)
          let _ ← runVirtual0Sched P κ (midSched κ) p.2
          let v1? ← queryParty 1 (q κ)
          pure (decide (v0?.isNone ∨ v0? ≠ v1?)))
        (plainSt P κ s0 s1Real))).map Prod.fst =
      (P.init1 κ).eval.bind fun s1Virt =>
        (runDirectSched P κ (preSched κ) s0 s1Virt).eval.bind fun p0 =>
          (P.onInput0 κ (q κ) p0.1).eval.bind fun q0 =>
            (P.init0 κ).eval.bind fun s0Virt =>
              (runDirectSched P κ (preSched κ) s0Virt s1Real).eval.bind fun p1 =>
                (P.onInput0 κ (q κ) p1.1).eval.bind fun r1 =>
                  (runDirectSched P κ (midSched κ) r1.2 p1.2).eval.bind fun t1 =>
                    (P.onInput1 κ (q κ) t1.2).eval.bind fun u1 =>
                      PMF.pure (decide (q0.1.isNone ∨ q0.1 ≠ u1.1)) := by
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun s1Virt => ?_)
    rw [runFrom_runVirtual1Sched, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨s0', _⟩ => ?_)
    rw [runFrom_plain_inl]
    simp only [↓reduceIte, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun ⟨v0?, s0''⟩ =>
      eval_splitView_phase1 P (preSched κ) (midSched κ) (q κ) κ s0'' s1Real v0?)
  refine (congrArg (PMF.bind _) (funext hinner)).trans ?_
  pmf_swap

/-- Exact real-world execution law of `predictROEnv` against `P.toProtocol` and `dummyAdversary`
at `C = empty`: identical to `splitAgreeGame P`. -/
public theorem eval_exec_real_predictROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg)
    (preSched midSched : ℕ → List TwoPartyRelayDir) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅
        (predictROEnv P preSched midSched q) κ z).eval =
      splitAgreeGame P κ (preSched κ) (midSched κ) (q κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainSt P κ s0 s1)) from rfl]
  simp only [splitAgreeGame, party0Out, predictROEnv, ProbComp.eval_bind, PMF.bind_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  have hinner (s1Real : S1) :
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (do
          let v1Sim? ← ProbOracleComp.sample (party1Out P κ (preSched κ) (midSched κ) (q κ))
          let s1Virt ← ProbOracleComp.sample (P.init1 κ)
          let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
          let v0? ← queryParty 0 (q κ)
          pure (decide (v1Sim?.isSome ∧ v0? = v1Sim?)))
        (plainSt P κ s0 s1Real))).map Prod.fst =
      (P.init1 κ).eval.bind fun s1Virt =>
        (runDirectSched P κ (preSched κ) s0 s1Virt).eval.bind fun p0 =>
          (P.onInput0 κ (q κ) p0.1).eval.bind fun q0 =>
            (party1Out P κ (preSched κ) (midSched κ) (q κ)).eval.bind fun v1Sim? =>
              PMF.pure (decide (q0.1.isSome ∧ q0.1 = v1Sim?)) := by
    rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
    have hbody (v1Sim? : Option Value) :
        (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
          (do
            let s1Virt ← ProbOracleComp.sample (P.init1 κ)
            let _ ← runVirtual1Sched P κ (preSched κ) s1Virt
            let v0? ← queryParty 0 (q κ)
            pure (decide (v1Sim?.isSome ∧ v0? = v1Sim?)))
          (plainSt P κ s0 s1Real))).map Prod.fst =
        (P.init1 κ).eval.bind fun s1Virt =>
          (runDirectSched P κ (preSched κ) s0 s1Virt).eval.bind fun p0 =>
            (P.onInput0 κ (q κ) p0.1).eval.bind fun q0 =>
              PMF.pure (decide (q0.1.isSome ∧ q0.1 = v1Sim?)) := by
      rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun s1Virt => ?_)
      rw [runFrom_runVirtual1Sched, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun ⟨s0', _⟩ => ?_)
      rw [runFrom_plain_inl]
      simp only [↓reduceIte, PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun ⟨v0?, _⟩ => ?_)
      congr 1
      cases v0? <;> cases v1Sim? <;> simp [eq_comm]
    simp_rw [hbody]
    pmf_swap
  drop_uniform with s1Real
  exact hinner s1Real

/-! ### Exact real-world laws for zero-coin `directSplitROEnv` and `guessROEnv` -/

/-- Exact real-world execution law of the 2-query zero-coin `directSplitROEnv` against
`P.toProtocol` and `dummyAdversary` at `C = empty`: identical to `splitDisagreeGame P kappa [] []
(q kappa)`. -/
public theorem eval_exec_real_directSplitROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q : ℕ → Query) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (directSplitROEnv q) κ z).eval =
      splitDisagreeGame P κ [] [] (q κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainSt P κ s0 s1)) from rfl]
  simp only [splitDisagreeGame, party0Out, party1Out, directSplitROEnv, runDirectSched,
    pure_bind, ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun s0 => ?_)
  have hinner (s1 : S1) :
      (Machine.closeEval ((corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).runFrom
        (do
          let v0? ← queryParty 0 (q κ)
          let v1? ← queryParty 1 (q κ)
          pure (decide (v0?.isNone ∨ v0? ≠ v1?)))
        (plainSt P κ s0 s1))).map Prod.fst =
      (P.onInput0 κ (q κ) s0).eval.bind fun q0 =>
        (P.onInput1 κ (q κ) s1).eval.bind fun u1 =>
          PMF.pure (decide (q0.1.isNone ∨ q0.1 ≠ u1.1)) := by
    rw [runFrom_plain_inl]
    simp only [↓reduceIte, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨v0?, s0'⟩ => ?_)
    rw [runFrom_plain_inl]
    simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte, PMF.map_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  refine (congrArg (PMF.bind _) (funext hinner)).trans ?_
  pmf_swap

private theorem exists_option_mode {Value : Type} (μ : PMF (Option Value)) :
    ∃ o : Option Value,
      ∀ v : Value, μ (some v) ≤ match o with | none => 0 | some vStar => μ (some vStar) := by
  classical
  by_cases h0 : ∀ v : Value, μ (some v) = 0
  · exact ⟨none, fun v => by simp [h0 v]⟩
  · push Not at h0
    obtain ⟨v₀, hv₀⟩ := h0
    let c : ℝ≥0∞ := μ (some v₀)
    let S : Set Value := {v | c ≤ μ (some v)}
    have hfin : S.Finite := by
      by_contra hinf
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hv₀)
      have h1lt : (1 : ℝ≥0∞) < c * (n : ℝ≥0∞) := by
        rw [← ENNReal.mul_inv_cancel hv₀ (PMF.apply_ne_top μ (some v₀))]
        exact ENNReal.mul_lt_mul_right hv₀ (PMF.apply_ne_top μ (some v₀)) hn
      obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
      have hle : c * (t.card : ℝ≥0∞) ≤ 1 := calc
        c * (t.card : ℝ≥0∞) = ∑ _ ∈ t, c := by simp [mul_comm]
        _ ≤ ∑ v ∈ t, μ (some v) := Finset.sum_le_sum fun v hv => ht hv
        _ = ∑ x ∈ t.image some, μ x :=
          (Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)).symm
        _ ≤ ∑' x, μ x := sum_le_tsum (t.image some)
        _ = 1 := μ.tsum_coe
      exact not_lt_of_ge (hcard ▸ hle) h1lt
    have hne : hfin.toFinset.Nonempty := ⟨v₀, hfin.mem_toFinset.mpr (le_rfl : c ≤ μ (some v₀))⟩
    obtain ⟨vStar, hvStar, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => μ (some v)) hne
    refine ⟨some vStar, fun v => ?_⟩
    by_cases hv : v ∈ hfin.toFinset
    · exact hmax v hv
    · have hlt : μ (some v) < c := lt_of_not_ge (fun h => hv (hfin.mem_toFinset.mpr h))
      exact hlt.le.trans (hfin.mem_toFinset.mp hvStar)

/-- Classical mode of `(party0Out P kappa [] (q kappa)).eval`: either `none` (when every `some v`
has probability `0`) or `some vStar` maximizing `((party0Out P kappa [] (q kappa)).eval) (some v)`
over all `v : Value`. -/
public noncomputable def party0OutMode {Query Value S0 S1 Msg : Type}
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q : ℕ → Query) (κ : ℕ) : Option Value :=
  Classical.choose (exists_option_mode (party0Out P κ [] (q κ)).eval)

/-- Exact real-world execution law of the 1-query zero-coin `guessROEnv` against `P.toProtocol` and
`dummyAdversary` at `C = empty`. -/
public theorem eval_exec_real_guessROEnv {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q : ℕ → Query)
    (guess : ℕ → Option Value) (κ : ℕ) (z : List Bool) :
    (exec P.toProtocol (dummyAdversary 2 _ _) ∅ (guessROEnv q guess) κ z).eval =
      (party0Out P κ [] (q κ)).eval.map fun v0? =>
        decide ((guess κ).isSome ∧ v0? = guess κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (P.toProtocol κ ∅)).init =
      (do let s0 ← P.init0 κ; let s1 ← P.init1 κ; pure (plainSt P κ s0 s1)) from rfl]
  simp only [party0Out, guessROEnv, runDirectSched, pure_bind, ProbComp.eval_bind,
    PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun s0 => congrArg (PMF.bind _) (funext fun s1 => ?_))
  change (Machine.closeEval ((corruptRouter ∅ (P.toProtocol κ ∅)).runFrom
      (queryParty 0 (q κ) >>= fun v0? => pure (decide ((guess κ).isSome ∧ v0? = guess κ)))
      (plainSt P κ s0 s1))).map Prod.fst = _
  rw [runFrom_plain_inl]
  simp only [↓reduceIte, PMF.map_bind, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]

/-- `party0OutMode P q kappa` maximizes the `ℝ≥0` probability that `party0Out P kappa [] (q kappa)`
outputs `some v` over all `v : Value`. -/
public theorem succProbability_party0Out_eq_some_le_mode
    {Query Value S0 S1 Msg : Type} [DecidableEq Value]
    (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (q : ℕ → Query) (κ : ℕ) (v : Value) :
    Game.succProbability
        ((party0Out P κ [] (q κ)).eval.map fun v0? => decide (v0? = some v)) ≤
      Game.succProbability
        ((party0Out P κ [] (q κ)).eval.map fun v0? =>
          decide ((party0OutMode P q κ).isSome ∧ v0? = party0OutMode P q κ)) := by
  have hmode := Classical.choose_spec (exists_option_mode (party0Out P κ [] (q κ)).eval)
  have hrhs : ((party0Out P κ [] (q κ)).eval.map fun v0? =>
        decide ((party0OutMode P q κ).isSome ∧ v0? = party0OutMode P q κ)) true =
      match party0OutMode P q κ with
      | none => 0
      | some vStar => (party0Out P κ [] (q κ)).eval (some vStar) := by
    cases hm : party0OutMode P q κ with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_and, decide_false,
        PMF.map, Function.comp_def, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte]
    | some vStar =>
      exact Probability.PMF.map_apply_eq_of_unique _ (a₀ := some vStar)
        (by simp) (fun _ _ h => (of_decide_eq_true h).2)
  rw [Game.succProbability, Game.succProbability, hrhs,
    Probability.PMF.map_apply_eq_of_unique _ (a₀ := some v) (by simp)
      (fun _ _ h => of_decide_eq_true h)]
  exact ENNReal.toNNReal_mono (by
    cases party0OutMode P q κ with
    | none => exact ENNReal.zero_ne_top
    | some vStar => exact PMF.apply_ne_top _ _) (hmode v)

/-- Any game `g` whose success probability dominates every single-value output probability of `mu`
has success probability at least the probability that independent draws from `mu` and `nu` agree on
some `some v`. -/
public theorem succProbability_optionAgree_le_of_forall_le
    {Value : Type} [DecidableEq Value] (μ ν : ProbComp (Option Value)) (g : Game)
    (h : ∀ v : Value,
      Game.succProbability (μ.eval.map fun v0? => decide (v0? = some v)) ≤
        Game.succProbability g) :
    Game.succProbability (ProbComp.eval do
      let v0? ← μ
      let v1? ← ν
      pure (decide (v0?.isSome ∧ v0? = v1?))) ≤ Game.succProbability g := by
  have hswap : (ProbComp.eval do
      let v0? ← μ
      let v1? ← ν
      pure (decide (v0?.isSome ∧ v0? = v1?))) =
      ν.eval.bind fun v1? => μ.eval.map fun v0? => decide (v0?.isSome ∧ v0? = v1?) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hswap]
  refine Game.succProbability_bind_le_of_support _ _ fun v1? _ => ?_
  cases v1? with
  | none =>
    have hfalse : ∀ v0? : Option Value, decide (v0?.isSome ∧ v0? = none) = false := by
      rintro (_ | _) <;> rfl
    simp [hfalse, PMF.map, Function.comp_def, PMF.bind_const, Game.succProbability]
  | some v =>
    have heq : (fun v0? : Option Value => decide (v0?.isSome ∧ v0? = some v)) =
        fun v0? => decide (v0? = some v) := funext fun v0? => by cases v0? <;> simp
    rw [heq]
    exact h v

/-- Exact complementarity of `splitAgreeProb` and `splitDisagreeProb`. -/
public theorem splitAgreeProb_add_splitDisagreeProb {Query Value S0 S1 Msg : Type}
    [DecidableEq Value] (P : TwoPartyPlainProtocol Query Value S0 S1 Msg) (κ : ℕ)
    (preSched midSched : List TwoPartyRelayDir) (q : Query) :
    splitAgreeProb P κ preSched midSched q + splitDisagreeProb P κ preSched midSched q = 1 := by
  have hcomp : splitDisagreeGame P κ preSched midSched q =
      (splitAgreeGame P κ preSched midSched q).map (!·) := by
    simp only [splitDisagreeGame, splitAgreeGame, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun v0? => congrArg (PMF.bind _) (funext fun v1? => ?_))
    congr 1
    cases v0? <;> cases v1? <;> simp
  rw [splitDisagreeProb, hcomp, Game.succProbability_not,
    splitAgreeProb, Game.succProbability_add_failProbability]

end Cslib.Crypto.Protocols.UC.RO
