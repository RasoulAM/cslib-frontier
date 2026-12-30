/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Typed-Push (`UC.TypedPush`) Lift of Random-Oracle UC Bit Commitment

Original library infrastructure (no cited theorem, no hardness assumption) lifting two-party,
single-session, static-corruption `roCommitProtocol` realizing `fcom` (`ROCommitment`, `Concrete`,
`Realize`, `ExecCut`) into `ucTypedPushSystem` (`UC.TypedPush.{PullBridge,PullBridgeConcrete,
Concrete}`). Adds the tightened `2`-call bound for `roCommitProtocol`
(down from `7`), the exact external-query characterization `roCommitSimExtQueries` of `roCommitSim`
(`0` for `{0, 1}`, `1` for `{1}`, `2` for `∅` and `{0}`, below total-call bound `3`), separate
real/ideal `ucPullBridgeFuel` schedules, and exact one-query fuel-timeout sharpness (advantage `1`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.roCommitSimExtQueries`: exact worst-case external `fcom`
  queries per activation of `roCommitSim` at `C`.
* `Cslib.Crypto.Protocols.UC.TypedPush.roCommitProbeEnv`: one-query probe deciding `true`.

## Main results

* `roCommit_typedPush_dummy_execCut`, `roCommit_typedPush_admissible_execCut`,
  `roCommit_typedPush_dummy_close`, `roCommit_typedPush_admissible_close`,
  `roCommit_typedPush_callBounded`, `isPPT_real_exec_roCommit_typedPush_of_cost`,
  `isPPT_ideal_exec_roCommit_typedPush_of_cost`, `isPPT_real_exec_roCommit_typedPush_execCut`,
  `isPPT_ideal_exec_roCommit_typedPush_execCut`, `isPPT_ideal_exec_roCommitSim_typedPush_execCut`:
  asymptotic, `Profile.execCut`, and closed strict-PPT (`IsPPT`) output-law lifts.
* `roCommitProtocol_isBounded`, `roCommitSim_isExtQueryBounded_iff`,
  `isExtQueryBounded_compSim_roCommitSim`, `isQueryBounded_run_roCommit_typedPush`,
  `isQueryBounded_run_fcom_roCommitSim_typedPush`, `isQueryBounded_run_fcom_roCommit_typedPush`,
  `eval_run_fcom_roCommitSim_typedPush_none_eq_zero`,
  `eval_run_fcom_roCommit_typedPush_none_eq_zero`: per-activation and reachable-run budgets, and
  ideal zero-timeout completion (real-side completion is
  `eval_run_ucTypedPushSystem_none_eq_zero`).
* `roCommit_typedPush_corruptBoth_dummy_indistinguishableWithin`,
  `roCommit_typedPush_corruptBoth_indistinguishableWithin`,
  `roCommit_typedPush_honestCommitter_dummy_indistinguishableWithin`,
  `roCommit_typedPush_corruptCommitter_dummy_indistinguishableWithin`,
  `roCommit_typedPush_dummy_indistinguishableWithin`, `roCommit_typedPush_indistinguishableWithin`,
  `roCommit_typedPush_execCut_dummy_runtime`: concrete `Game.IndistinguishableWithin` and
  `Computational.RuntimeBudget` lifts.
* `roCommitProbeEnv_isQueryBounded`, `roCommit_typedPush_real_fuel_sharpness`,
  `roCommit_typedPush_ideal_fuel_sharpness`,
  `not_roCommit_typedPush_indistinguishableWithin_of_fuel_lt`: one-query probe bound and exact
  fuel-timeout sharpness separations.

## Scope and model boundary

Wrapper-only: quantifies strictly over embedded pull-model wrappers (`ucProtoComp`, `ucAdvComp`,
`ucEnvComp`) in `ucTypedPushSystem`, not arbitrary native `PushComponent` or `EnvComponent`
participants; no ITM UC [Canetti2020] equivalence is claimed. Inherits two-party, single-session,
static corruption (`C : Finset (Fin 2)`), authenticated `0 → 1` channel, and **local** programmable
`froDyadic` (not global setup [CanettiDPW2007]). Admissible lifts retain
`SteadyAdversaryAdmissible`; `roCommitExecCutSource` adds a unary-polytime
`WordInterface.requestCost` bound on `Z`; `roCommit_typedPush_execCut_dummy_runtime`
fixes `dummyAdversary` (bounding `(Z, draw)` and `roCommitReplyCap`, not arbitrary-adversary
description sizes, `#5285`). Computational and `IsPPT` lifts take explicit
`ProbOracleComp.IsQueryBounded` / `Machine.IsExtQueryBounded` and `ucPullBridgeFuel` bounds
(real-only `IsPPT` uses only `ucPullBridgeFuel bZ tA`). Concrete `C = {0, 1}` lifts need only
external-query bounds; other concrete lifts inherit total-call budgets (`ucWithinCalls`,
`Machine.IsBounded`, unbounded local computation) from `ROCommitment.Concrete` while scaling ideal
fuel by `roCommitSimExtQueries`. At `bZ = 1`, real threshold `5` is exact (all `C`) and ideal
threshold `ucPullBridgeFuel 1 (roCommitSimExtQueries C)` is exact for nonempty `C` (`3`, `5`, `7`);
at `C = ∅` the second query needs an already-committed `fcom` and matching digest (unreachable in
one query from idle `fcom`), and for `bZ ≥ 2` each two-query delivery branch fires at most once, so
`ucPullBridgeFuel bZ 2` is sufficient rather than sharp.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Fig. 2.
* [R. Canetti, Y. Dodis, R. Pass, and S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007].
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Per-activation budgets, reachable-run sampling, and completion -/

/-- Exact worst-case number of external `fcom` queries issued by one activation of `roCommitSim`
at static corruption set `C`: `0` for `{0, 1}`, `1` for `{1}`, and `2` for `∅` and `{0}`. -/
@[expose] def roCommitSimExtQueries (C : Finset (Fin 2)) : ℕ :=
  if (1 : Fin 2) ∈ C then if (0 : Fin 2) ∈ C then 0 else 1 else 2

/-- Every initialization and activation of `roCommitProtocol` makes at most `2` sampling calls
(tightening `7` in `roCommitProtocol_polyBounded`: each `froDyadic` call draws at most once). -/
theorem roCommitProtocol_isBounded (saltBits outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (roCommitProtocol saltBits outBits κ C).IsBounded 2 := by
  have hhyb : (roCommitHybrid saltBits κ C).IsBounded 2 := by
    simpa only [Polynomial.eval_ofNat] using roCommitHybrid_polyBounded saltBits κ C
  have hro : (corruptRouter C ((froDyadic 2 ROCommitQuery outBits).toProtocol κ C)).IsBounded 1 :=
    isBounded_routeCorrupt C (froDyadic_isBounded 2 ROCommitQuery outBits κ C)
  refine ⟨?_, fun q ⟨sH, sR⟩ => ?_⟩
  · simp only [roCommitProtocol, compose, Machine.comp, hybridWrap, hybridWrapWith,
      roCommitHybrid, corruptRouter, IdealFunctionality.toProtocol, froDyadic, fro, pure_bind]
    exact .pure _ 2
  · let sH' : (roCommitHybrid saltBits κ C).State := sH
    have hwrap : OracleComp.IsQueryBounded
        (((hybridWrap (NQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery) (NR := RoutedNetR ℕ ℕ)
          (roCommitHybrid saltBits κ C)).handle q).run sH') 2 := by
      rcases q with p | q | q
      · rw [hybridWrap_handle_inl]
        exact isQueryBounded_liftParty (hhyb.2 (.inl p) sH')
      · rw [hybridWrap_handle_inr_inl]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (isQueryBounded_liftParty (hhyb.2 (.inr q) sH'))
      · rw [hybridWrap_handle_inr_inr]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query _).mono (by omega))
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.run_interpret (cost := fun _ => 1) (fun q' s' => ?_) hwrap sR)
    rcases q' with k | q'
    · change OracleComp.IsQueryBounded
        ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s') 1
      rw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (Machine.isQueryBounded_sample (.query k))
    · exact hro.2 q' s'

private theorem roCommitSim_isExtQueryBounded (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) :
    (roCommitSim saltBits outBits κ C).IsExtQueryBounded (roCommitSimExtQueries C) := by
  intro q s
  have hq : ∀ (x : ComIdealNetQ) {α : Type}
      {k : ComIdealNetR → ProbOracleComp (netSpec ComIdealNetQ ComIdealNetR) α} {n : ℕ},
      (∀ r, ProbOracleComp.IsQueryBounded (k r) n) →
      ProbOracleComp.IsQueryBounded (queryNet x >>= k) (n + 1) :=
    fun x _ _ n hk => ((ProbOracleComp.IsQueryBounded.query x).bind hk).mono (Nat.add_comm 1 n).le
  have hs : ∀ {α β : Type} (p : ProbComp α)
      {k : α → ProbOracleComp (netSpec ComIdealNetQ ComIdealNetR) β} {n : ℕ},
      (∀ a, ProbOracleComp.IsQueryBounded (k a) n) →
      ProbOracleComp.IsQueryBounded (ProbOracleComp.sample p >>= k) n :=
    fun p _ n hk => ((ProbOracleComp.IsQueryBounded.sample p).bind hk).mono (Nat.zero_add n).le
  by_cases h1 : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
    rcases q with _ | (_ | _ | c | o) | (⟨i, rq⟩ | rq) <;>
    simp only [roCommitSim, roCommitSimExtQueries, simROEval, StateT.run, h0, h1, ↓reduceIte,
      bind_assoc, pure_bind] <;>
    repeat' first
      | exact .pure _ _
      | refine hs _ fun _ => ?_
      | refine hq _ fun _ => ?_
      | split

/-- Exact external-query characterization of `roCommitSim` across all `C : Finset (Fin 2)`. -/
theorem roCommitSim_isExtQueryBounded_iff (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : ℕ) :
    (roCommitSim saltBits outBits κ C).IsExtQueryBounded q ↔ roCommitSimExtQueries C ≤ q := by
  refine ⟨fun h => ?_, (roCommitSim_isExtQueryBounded saltBits outBits κ C).mono⟩
  by_contra hlt
  by_cases h1 : (1 : Fin 2) ∈ C
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp [roCommitSimExtQueries, h0, h1] at hlt
    · simp only [roCommitSimExtQueries, h0, h1, ↓reduceIte, not_le, Nat.lt_one_iff] at hlt
      subst hlt
      have hb := h (.inr (.inl .readCommit)) {}
      simp only [roCommitSim, StateT.run, h0, ↓reduceIte] at hb
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hb).1 (by simp)
  · simp only [roCommitSimExtQueries, h1, ↓reduceIte, not_le] at hlt
    have hb := (h (.inr (.inl (.deliverCommit 0))) {}).mono (Nat.le_of_lt_succ hlt)
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [roCommitSim, StateT.run, h0, h1, ↓reduceIte] at hb
      have hb1 := (OracleComp.IsCostBounded.liftBind_iff.mp hb).2 (.inl none)
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hb1).1 (by simp)
    · simp only [roCommitSim, StateT.run, h0, h1, ↓reduceIte] at hb
      have hb1 := (OracleComp.IsCostBounded.liftBind_iff.mp hb).2 (.inr (some .receipt))
      simp only [Sum.elim_inr, Nat.sub_self, dyadicSample, ProbOracleComp.sample_bind,
        ProbOracleComp.sample_pure, bind_assoc, pure_bind] at hb1
      have hb2 := (OracleComp.IsCostBounded.liftBind_iff.mp hb1).2 0
      simp only [Sum.elim_inl, Nat.sub_zero] at hb2
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hb2).1 (by simp)

section Runs

variable (saltBits outBits : ℕ → ℕ) {AdvQ AdvR : Type}
  {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
    AdvQ AdvR} {C : Finset (Fin 2)}
  {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
  {ZD : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR}
  {κ bZ tA tZ fuel : ℕ} {z : List Bool}

/-- External-query budget `tA * roCommitSimExtQueries C` for `compSim (roCommitSim ...) A`. -/
theorem isExtQueryBounded_compSim_roCommitSim (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (roCommitSim saltBits outBits) A κ C).IsExtQueryBounded
      (tA * roCommitSimExtQueries C) :=
  hA.comp (roCommitSim_isExtQueryBounded saltBits outBits κ C)

/-- Sampling-call budget for a `fuel`-step typed-push run of `roCommitProtocol` (`2` calls/step). -/
theorem isQueryBounded_run_roCommit_typedPush (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (roCommitProtocol saltBits outBits) A C Z κ) z fuel).IsQueryBounded
      (tA + 2 + fuel * max tZ (max tA 2)) :=
  isQueryBounded_run_ucTypedPushSystem (roCommitProtocol_isBounded saltBits outBits κ C) hA hZ fuel

/-- Sampling-call budget for a `fuel`-step typed-push run of `fcom` with direct `roCommitSim`. -/
theorem isQueryBounded_run_fcom_roCommitSim_typedPush
    (hZ : OracleComp.IsQueryBounded (ZD κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem fcom.toProtocol (roCommitSim saltBits outBits) C ZD κ)
      z fuel).IsQueryBounded (3 + fuel * max tZ 3) := by
  simpa only [Nat.add_zero, Nat.max_zero, Polynomial.eval_ofNat] using
    isQueryBounded_run_ucTypedPushSystem (fcom_isBounded κ C)
      (roCommitSim_polyBounded saltBits outBits κ C) hZ fuel

/-- Sampling-call budget for a `fuel`-step typed-push run of `fcom` with composed simulator. -/
theorem isQueryBounded_run_fcom_roCommit_typedPush (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ)
      z fuel).IsQueryBounded (ucCompSimBound 3 tA + fuel * max tZ (ucCompSimBound 3 tA)) := by
  have hS : (roCommitSim saltBits outBits κ C).IsBounded 3 := by
    simpa only [Polynomial.eval_ofNat] using roCommitSim_polyBounded saltBits outBits κ C
  simpa only [Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem (fcom_isBounded κ C) (hA.comp hS) hZ fuel

/-- Zero timeout for `roCommitSim` at `ucPullBridgeFuel bZ (roCommitSimExtQueries C)`. -/
theorem eval_run_fcom_roCommitSim_typedPush_none_eq_zero
    (hZ : ProbOracleComp.IsQueryBounded (ZD κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ (roCommitSimExtQueries C) ≤ fuel) :
    (run (ucTypedPushSystem fcom.toProtocol (roCommitSim saltBits outBits) C ZD κ)
      z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C ZD κ z hZ
    (roCommitSim_isExtQueryBounded saltBits outBits κ C) hfuel

/-- Zero timeout for `fcom` with `compSim (roCommitSim ...) A` at tight ideal fuel. -/
theorem eval_run_fcom_roCommit_typedPush_none_eq_zero
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ucPullBridgeFuel bZ (tA * roCommitSimExtQueries C) ≤ fuel) :
    (run (ucTypedPushSystem fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ)
      z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (isExtQueryBounded_compSim_roCommitSim saltBits outBits hA) hfuel

end Runs

/-! ### Concrete `Game.IndistinguishableWithin` and `RuntimeBudget` lifts -/

private theorem extQueryBounded_of_ucWithinCalls {AdvQ AdvR : Type} {κ qZ : ℕ}
    {test : UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR} (h : ucWithinCalls κ qZ test) :
    ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
  h.of_le fun q => by cases q <;> simp

section ConcreteDummy

variable {Resource : Type*} (saltBits outBits : ℕ → ℕ)
  {Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput
    ROCommitRoutedQ ROCommitRoutedR → Prop}
  {bZ qZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}

private theorem lift_dummy_indistinguishableWithin {ε : ℕ → Resource → ℝ≥0}
    (hEm : Game.IndistinguishableWithin (ucDummyGame (roCommitProtocol saltBits outBits))
      (ucGame fcom.toProtocol (roCommitSim saltBits outBits)) Within ε)
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (roCommitSimExtQueries test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcom.toProtocol (roCommitSim saltBits outBits) fuel₂) Within ε :=
  ucTypedPushGame_indistinguishableWithin hEm
    (fun κ r test hw => ⟨_, 1, hZ κ r test hw, Machine.isExtQueryBounded_id _, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨_, _, hZ κ r test hw,
      roCommitSim_isExtQueryBounded saltBits outBits κ test.corrupted, hfuel₂ κ r test hw⟩)

/-- Exact zero-error embedded typed-push dummy-adversary realization for `C = {0, 1}`, needing only
external-query bound `bZ` (no coin bound) and ideal fuel `ucPullBridgeFuel (bZ κ r) 0`. -/
theorem roCommit_typedPush_corruptBoth_dummy_indistinguishableWithin
    (hC : ∀ κ r test, Within κ r test → test.corrupted = {0, 1})
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 0 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcom.toProtocol (roCommitSim saltBits outBits) fuel₂) Within 0 :=
  lift_dummy_indistinguishableWithin saltBits outBits
    (roCommit_corruptBoth_dummy_indistinguishableWithin saltBits outBits Within hC) hZ hfuel₁
    fun κ r test hw => by simpa [hC κ r test hw, roCommitSimExtQueries] using hfuel₂ κ r test hw

/-- Concrete embedded typed-push dummy-adversary realization for an honest committer (`0 ∉ C`),
with ideal fuel indexed by `roCommitSimExtQueries test.corrupted` (`1` at `{1}`, `2` at `∅`). -/
theorem roCommit_typedPush_honestCommitter_dummy_indistinguishableWithin
    (hW : ∀ κ r test, Within κ r test →
      (0 : Fin 2) ∉ test.corrupted ∧ ucWithinCalls κ (qZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (qZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (qZ κ r) (roCommitSimExtQueries test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcom.toProtocol (roCommitSim saltBits outBits) fuel₂) Within
      (fun κ r => ((qZ κ r - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltBits κ) :=
  lift_dummy_indistinguishableWithin saltBits outBits
    (roCommit_honestCommitter_dummy_indistinguishableWithin saltBits outBits Within qZ hW)
    (fun κ r test hw => extQueryBounded_of_ucWithinCalls (hW κ r test hw).2) hfuel₁ hfuel₂

/-- Concrete embedded typed-push dummy-adversary realization for `C = {0}`, with real fuel
`ucPullBridgeFuel (qZ κ r) 1` and ideal fuel `ucPullBridgeFuel (qZ κ r) 2`. -/
theorem roCommit_typedPush_corruptCommitter_dummy_indistinguishableWithin
    (hW : ∀ κ r test, Within κ r test → test.corrupted = {0} ∧ ucWithinCalls κ (qZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (qZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (qZ κ r) 2 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcom.toProtocol (roCommitSim saltBits outBits) fuel₂) Within
      (fun κ r => ((qZ κ r).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ outBits κ) :=
  lift_dummy_indistinguishableWithin saltBits outBits
    (roCommit_corruptCommitter_dummy_indistinguishableWithin saltBits outBits Within qZ hW)
    (fun κ r test hw => extQueryBounded_of_ucWithinCalls (hW κ r test hw).2) hfuel₁
    fun κ r test hw => by simpa [(hW κ r test hw).1, roCommitSimExtQueries] using hfuel₂ κ r test hw

/-- Concrete embedded typed-push dummy-adversary realization across all `C : Finset (Fin 2)`. -/
theorem roCommit_typedPush_dummy_indistinguishableWithin
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (qZ κ r) 1 ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (qZ κ r) (roCommitSimExtQueries test.corrupted) ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcom.toProtocol (roCommitSim saltBits outBits) fuel₂) Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ (qZ κ r)) :=
  lift_dummy_indistinguishableWithin saltBits outBits
    (roCommit_dummy_indistinguishableWithin saltBits outBits Within qZ hW)
    (fun κ r test hw => extQueryBounded_of_ucWithinCalls (hW κ r test hw)) hfuel₁ hfuel₂

end ConcreteDummy

section ConcreteGeneral

variable {AdvQ AdvR : Type} {Resource : Type*} (saltBits outBits : ℕ → ℕ)
  (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
    AdvQ AdvR)
  {Within : ℕ → Resource → UCTest 2 CommitmentInput CommitmentOutput AdvQ AdvR → Prop}
  {fuel₁ fuel₂ : ℕ → List Bool → ℕ}

/-- Exact zero-error embedded typed-push realization against any `tA`-external-query adversary `A`
for `C = {0, 1}`, with no coin bounds and ideal fuel `ucPullBridgeFuel (bZ κ r) 0`. -/
theorem roCommit_typedPush_corruptBoth_indistinguishableWithin
    {bZ : ℕ → Resource → ℕ} {tA : ℕ → ℕ}
    (hC : ∀ κ r test, Within κ r test → test.corrupted = {0, 1})
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hA : ∀ κ, (A κ {0, 1}).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 0 ≤ fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) A fuel₁)
      (ucTypedPushGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) fuel₂)
      Within 0 :=
  ucTypedPushGame_indistinguishableWithin
    (roCommit_corruptBoth_indistinguishableWithin saltBits outBits A Within hC)
    (fun κ r test hw => ⟨bZ κ r, tA κ, hZ κ r test hw, hC κ r test hw ▸ hA κ, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨bZ κ r, 0, hZ κ r test hw, by
      rw [hC κ r test hw]
      simpa [Machine.IsExtQueryBounded, roCommitSimExtQueries] using
        isExtQueryBounded_compSim_roCommitSim saltBits outBits (hA κ), hfuel₂ κ r test hw⟩)

/-- Concrete embedded typed-push realization against any `qA`-call adversary `A` (all `C`),
inheriting total-call `qZ`, `qA` for the error while scaling ideal fuel by
`qA κ * roCommitSimExtQueries test.corrupted` instead of `ucCompSimBound 3 (qA κ)`. -/
theorem roCommit_typedPush_indistinguishableWithin
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) {qZ : ℕ → Resource → ℕ}
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test → ucPullBridgeFuel (qZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (qZ κ r) (qA κ * roCommitSimExtQueries test.corrupted) ≤
        fuel₂ κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) A fuel₁)
      (ucTypedPushGame fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) fuel₂) Within
      (fun κ r => roCommitConcreteDummyError saltBits outBits κ
        (ucAbsorbBound (qZ κ r) (qA κ))) :=
  ucTypedPushGame_indistinguishableWithin
    (roCommit_indistinguishableWithin saltBits outBits A qA hA Within qZ hW)
    (fun κ r test hw => ⟨qZ κ r, qA κ, extQueryBounded_of_ucWithinCalls (hW κ r test hw),
      (hA κ test.corrupted).isExtQueryBounded, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ⟨qZ κ r, qA κ * roCommitSimExtQueries test.corrupted,
      extQueryBounded_of_ucWithinCalls (hW κ r test hw),
      isExtQueryBounded_compSim_roCommitSim saltBits outBits
        (hA κ test.corrupted).isExtQueryBounded, hfuel₂ κ r test hw⟩)

end ConcreteGeneral

/-- Concrete `Computational.RuntimeBudget` dummy-adversary lift of
`roCommit_execCut_dummy_concreteWitness` (no growth hypothesis; fixes `dummyAdversary`, `#5285`),
requiring query and fuel bounds only on `(draw κ).eval.support`. -/
theorem roCommit_typedPush_execCut_dummy_runtime {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) (κ : ℕ) (b : Computational.RuntimeBudget)
    (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR)
    (draw : Computational.Sampler)
    (htest : (roCommitExecCutRuntimeSource saltBits outBits roCommitRealNetPort).tester κ b
      (dummyAdversary 2 _ _) C Z draw)
    {bZ : List Bool → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hfuel₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 1 ≤ fuel₁ κ z)
    (hfuel₂ : ∀ z ∈ (draw κ).eval.support,
      ucPullBridgeFuel (bZ z) (roCommitSimExtQueries C) ≤ fuel₂ κ z) :
    (roCommitExecCutRuntimeTarget roCommitRealNetPort).adversary (roCommitSim saltBits outBits) ∧
      (roCommitExecCutRuntimeTarget roCommitRealNetPort).tester κ b
        (roCommitSim saltBits outBits) C Z draw ∧
      Game.advantage
        (Computational.sampled (fun κ' z => exec (ucTypedPushSystem
          (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ') z (fuel₁ κ' z)) draw κ)
        (Computational.sampled (fun κ' z => exec (ucTypedPushSystem fcom.toProtocol
          (roCommitSim saltBits outBits) C Z κ') z (fuel₂ κ' z)) draw κ) ≤
        roCommitConcreteDummyError saltBits outBits κ (2 * b.env.steps) := by
  have hw := roCommit_execCut_dummy_concreteWitness hp
  refine ⟨hw.eligible, hw.carry κ b C Z draw htest, ?_⟩
  have hbd := hw.bound κ b C Z draw htest
  dsimp only [Computational.sampled] at hbd ⊢
  rwa [PMF.bind_congr_on_support _ _ _ fun z hz => eval_exec_ucTypedPushSystem
      (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C Z κ z
      (hZb z hz) (Machine.isExtQueryBounded_id _) (hfuel₁ z hz),
    PMF.bind_congr_on_support _ _ _ fun z hz => eval_exec_ucTypedPushSystem
      fcom.toProtocol (roCommitSim saltBits outBits) C Z κ z
      (hZb z hz) (roCommitSim_isExtQueryBounded saltBits outBits κ C) (hfuel₂ z hz)]

/-! ### Asymptotic, `Profile.execCut`, and closed strict-PPT output-law lifts -/

section Asymptotic

variable {saltBits outBits : ℕ → ℕ} {AdvQ AdvR : Type}
  {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
    AdvQ AdvR} {C : Finset (Fin 2)} {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
  {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}

private theorem typedPush_close_two_fuel {S : FcomAdversary AdvQ AdvR}
    (hclose : Computational.Close (UC.exec (roCommitProtocol saltBits outBits) A C Z)
      (UC.exec fcom.toProtocol S C Z))
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (roCommitProtocol saltBits outBits) A C Z κ)
        z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem fcom.toProtocol S C Z κ) z (fuel₂ κ z)) :=
  (Computational.Close.of_eval_eq fun κ z =>
    eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z) (hAb κ) (hfuel₁ κ z)).trans <|
    hclose.trans <| Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z) (hSb κ) (hfuel₂ κ z)).symm

/-- Asymptotic call-bounded statistical embedded typed-push lift (unbounded local computation;
wrappers only; not ITM UC [Canetti2020]), with simulator budget `pA * 4 + 3`, negligible error
`roCommitError`, and tight ideal fuel `pA.eval κ * roCommitSimExtQueries C`. -/
theorem roCommit_typedPush_callBounded (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ)
    (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR) {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    (compSim (roCommitSim saltBits outBits) A).PolyBounded (pA * 4 + 3) ∧
      ∀ pZ : Polynomial ℕ, Negligible (roCommitError saltBits outBits pA pZ) ∧
        ∀ (C : Finset (Fin 2)) (Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ) ≤ fuel₁ →
            ucPullBridgeFuel (pZ.eval κ) (pA.eval κ * roCommitSimExtQueries C) ≤ fuel₂ →
            Game.advantage
              (exec (ucTypedPushSystem (roCommitProtocol saltBits outBits) A C Z κ) z fuel₁).eval
              (exec (ucTypedPushSystem fcom.toProtocol
                (compSim (roCommitSim saltBits outBits) A) C Z κ) z fuel₂).eval ≤
              roCommitError saltBits outBits pA pZ κ := by
  refine ⟨?_, fun pZ => ⟨negligible_roCommitDummyError hSalt hOut (absorbPoly pZ pA),
    fun C Z hZ κ z fuel₁ fuel₂ hf1 hf2 => ?_⟩⟩
  · simpa only [show (3 : Polynomial ℕ) + 1 = 4 by norm_num] using
      compSim_polyBounded (roCommitSim_polyBounded saltBits outBits) hA
  · have hInd := roCommit_typedPush_indistinguishableWithin saltBits outBits A hA
      (Within := fun κ' (_ : Unit) test => κ' = κ ∧ test = ⟨C, Z, z⟩)
      (qZ := fun κ' _ => pZ.eval κ') (fuel₁ := fun _ _ => fuel₁) (fuel₂ := fun _ _ => fuel₂)
      (fun | _, _, _, ⟨rfl, rfl⟩ => hZ κ z) (fun | _, _, _, ⟨rfl, _⟩ => hf1)
      (fun | _, _, _, ⟨rfl, rfl⟩ => hf2)
    simpa only [ucTypedPushGame, typedPushGame, roCommitError, roCommitDummyError,
      roCommitConcreteDummyError, eval_absorbPoly, ucAbsorbBound] using
      hInd κ () ⟨C, Z, z⟩ ⟨rfl, rfl⟩

section ComputationalLifts

variable (hp : ROCommitParamsEfficient saltBits outBits)
  (hSalt : ∀ᶠ κ in Filter.atTop, κ ≤ saltBits κ) (hOut : ∀ᶠ κ in Filter.atTop, κ ≤ outBits κ)
include hp hSalt hOut

/-- Asymptotic strict-PPT dummy-adversary lift for every strict-PPT, query-bounded environment
(no `WordInterface.requestCost` hypothesis; wrappers only, not ITM UC [Canetti2020]). -/
theorem roCommit_typedPush_dummy_close (C : Finset (Fin 2))
    {ZD : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR}
    (hZ : ZD.IsPPT fcomPartyPort roCommitRealNetPort)
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ κ z))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (roCommitSimExtQueries C) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (roCommitProtocol saltBits outBits)
        (dummyAdversary 2 _ _) C ZD κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem fcom.toProtocol
        (roCommitSim saltBits outBits) C ZD κ) z (fuel₂ κ z)) :=
  typedPush_close_two_fuel
    ((roCommit_dummy_witness hp hSalt hOut).close C ZD (roCommitSource_tests_dummy C hZ))
    hZb (fun _ => Machine.isExtQueryBounded_id _)
    (fun κ => roCommitSim_isExtQueryBounded saltBits outBits κ C) hfuel₁ hfuel₂

/-- Asymptotic strict-PPT admissible-adversary lift of `roCommit_admissible_witness`
(`roCommitSource`: `SteadyAdversaryAdmissible` and `AdversaryCap`). -/
theorem roCommit_typedPush_admissible_close (control : WordPort AdvQ AdvR)
    (hA : (roCommitSource control).Eligible control A) (C : Finset (Fin 2))
    (hZ : (roCommitSource control).Tests fcomPartyPort control A C Z)
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * roCommitSimExtQueries C) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (roCommitProtocol saltBits outBits) A C Z κ)
        z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem fcom.toProtocol
        (compSim (roCommitSim saltBits outBits) A) C Z κ) z (fuel₂ κ z)) :=
  typedPush_close_two_fuel ((roCommit_admissible_witness hp hSalt hOut control hA).close C Z hZ)
    hZb hAb (fun κ => isExtQueryBounded_compSim_roCommitSim saltBits outBits (hAb κ)) hfuel₁ hfuel₂

/-- `Profile.execCut`-hardened dummy-adversary lift into `ucTypedPushSystem`, carrying
`roCommitExecCutSource` tests to `fcomExecCutTarget` with separate tight fuel schedules. -/
theorem roCommit_typedPush_dummy_execCut :
    (fcomExecCutTarget roCommitRealNetPort).Eligible roCommitRealNetPort
        (roCommitSim saltBits outBits) ∧
      ∀ C Z, (roCommitExecCutSource roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
          (dummyAdversary 2 _ _) C Z →
        (fcomExecCutTarget roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
            (roCommitSim saltBits outBits) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (roCommitSimExtQueries C) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem (roCommitProtocol saltBits outBits)
                (dummyAdversary 2 _ _) C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem fcom.toProtocol
                (roCommitSim saltBits outBits) C Z κ) z (fuel₂ κ z)) := by
  have hw := roCommit_execCut_dummy_witness hp hSalt hOut
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hf1 hf2 =>
    typedPush_close_two_fuel (hw.close C Z hZ) hZb (fun _ => Machine.isExtQueryBounded_id _)
      (fun κ => roCommitSim_isExtQueryBounded saltBits outBits κ C) hf1 hf2⟩⟩

/-- `Profile.execCut`-hardened admissible-adversary lift into `ucTypedPushSystem`, carrying
`roCommitExecCutSource` tests to `fcomExecCutTarget` with tight fuels. -/
theorem roCommit_typedPush_admissible_execCut (control : WordPort AdvQ AdvR)
    (hA : (roCommitExecCutSource control).Eligible control A) :
    (fcomExecCutTarget control).Eligible control (compSim (roCommitSim saltBits outBits) A) ∧
      ∀ C Z, (roCommitExecCutSource control).Tests fcomPartyPort control A C Z →
        (fcomExecCutTarget control).Tests fcomPartyPort control
            (compSim (roCommitSim saltBits outBits) A) C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * roCommitSimExtQueries C) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem (roCommitProtocol saltBits outBits) A C Z κ)
                z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem fcom.toProtocol
                (compSim (roCommitSim saltBits outBits) A) C Z κ) z (fuel₂ κ z)) := by
  have hw := roCommit_execCut_admissible_witness hp hSalt hOut control hA
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hAb hf1 hf2 =>
    typedPush_close_two_fuel (hw.close C Z hZ) hZb hAb
      (fun κ => isExtQueryBounded_compSim_roCommitSim saltBits outBits (hAb κ)) hf1 hf2⟩⟩

end ComputationalLifts

section OutputPPT

variable (hp : ROCommitParamsEfficient saltBits outBits) {fuel : ℕ → List Bool → ℕ}
include hp

section OfCost
variable {control : WordPort AdvQ AdvR} (hA : A.IsPPT roCommitRealNetPort control)
  (hAcost : AdversaryRequestCostBounded roCommitRealNetPort control A) (C : Finset (Fin 2))
  (hZ : Z.IsPPT fcomPartyPort control)
  (hcost : ∃ B, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧ ∀ κ z,
    OracleComp.IsCostBounded (WordInterface.exec fcomPartyPort control).requestCost (Z κ z)
      (B (κ, z)))
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
include hA hAcost hZ hcost hZb hAb

/-- Closed strict-PPT law for the fueled real run (no `SteadyAdversaryAdmissible`, real fuel). -/
theorem isPPT_real_exec_roCommit_typedPush_of_cost
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (roCommitProtocol saltBits outBits) A C Z κ) z (fuel κ z) :=
  (isPPT_real_exec_roCommit_of_cost hp hA hAcost C hZ hcost).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z) (hAb κ) (hfuel κ z)).symm

/-- Closed strict-PPT law for the fueled ideal `compSim` run (no `SteadyAdversaryAdmissible`). -/
theorem isPPT_ideal_exec_roCommit_typedPush_of_cost
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * roCommitSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ)
        z (fuel κ z) :=
  (isPPT_ideal_exec_roCommit_of_cost hp hA hAcost C hZ hcost).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ _ C Z κ z (hZb κ z)
      (isExtQueryBounded_compSim_roCommitSim saltBits outBits (hAb κ)) (hfuel κ z)).symm
end OfCost

section ExecCut
variable (control : WordPort AdvQ AdvR) (hA : (roCommitExecCutSource control).Eligible control A)
  (C : Finset (Fin 2)) (hZ : (roCommitExecCutSource control).Tests fcomPartyPort control A C Z)
  (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
  (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
include hA hZ hZb hAb

/-- Closed strict-PPT law for the fueled real run under `roCommitExecCutSource` (real-only fuel). -/
theorem isPPT_real_exec_roCommit_typedPush_execCut
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem (roCommitProtocol saltBits outBits) A C Z κ) z (fuel κ z) :=
  isPPT_real_exec_roCommit_typedPush_of_cost hp hA.1 hA.2.requestCostBounded C hZ.1 hZ.2
    hZb hAb hfuel

/-- Closed strict-PPT law for the fueled ideal `compSim` run under `roCommitExecCutSource`. -/
theorem isPPT_ideal_exec_roCommit_typedPush_execCut
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * roCommitSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem fcom.toProtocol (compSim (roCommitSim saltBits outBits) A) C Z κ)
        z (fuel κ z) :=
  isPPT_ideal_exec_roCommit_typedPush_of_cost hp hA.1 hA.2.requestCostBounded C hZ.1 hZ.2
    hZb hAb hfuel
end ExecCut

/-- Closed strict-PPT law for direct `roCommitSim` under `roCommitExecCutSource`. -/
theorem isPPT_ideal_exec_roCommitSim_typedPush_execCut (C : Finset (Fin 2))
    {ZD : Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR}
    (hZ : (roCommitExecCutSource roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
      (dummyAdversary 2 _ _) C ZD)
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (roCommitSimExtQueries C) ≤ fuel κ z) :
    IsPPT encBool fun κ z =>
      exec (ucTypedPushSystem fcom.toProtocol (roCommitSim saltBits outBits) C ZD κ) z (fuel κ z) :=
  (isPPT_ideal_exec_roCommit_execCut hp roCommitRealNetPort
    roCommitExecCutSource_eligible_dummy C hZ).congr fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy, eval_exec_ucTypedPushSystem _ _ C ZD κ z (hZb κ z)
        (roCommitSim_isExtQueryBounded saltBits outBits κ C) (hfuel κ z)]

end OutputPPT
end Asymptotic

/-! ### Exact one-query fuel-timeout sharpness -/

/-- One-query probe environment sending `q` to the adversary and deciding `true`. -/
@[expose] def roCommitProbeEnv (q : ROCommitRoutedQ) :
    Environment 2 CommitmentInput CommitmentOutput ROCommitRoutedQ ROCommitRoutedR :=
  fun _ _ => (fun _ => true) <$> ProbOracleComp.query (.inr q)

/-- `roCommitProbeEnv q` makes at most one total call. -/
theorem roCommitProbeEnv_isQueryBounded (q : ROCommitRoutedQ) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (roCommitProbeEnv q κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

private theorem roCommitProbeEnv_isExtQueryBounded (q : ROCommitRoutedQ) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (roCommitProbeEnv q κ z) 1 :=
  (roCommitProbeEnv_isQueryBounded q κ z).of_le fun op => by cases op <;> simp

private theorem eval_run_eq_pure_none_of_le {envSig : PortSig} {nodeSig : PushRole → PortSig}
    (S : TypedSystem envSig nodeSig) (z : List Bool) {f f₀ : ℕ} (hle : f ≤ f₀)
    (h0 : (run S z f₀).eval = PMF.pure none) : (run S z f).eval = PMF.pure none := by
  ext (_ | b)
  · rw [PMF.pure_apply, ite_eq_left rfl]
    exact le_antisymm (PMF.coe_le_one _ _) (by simpa [h0] using eval_run_none_antitone S z hle)
  · rw [PMF.pure_apply, ite_eq_right (by simp)]
    exact le_antisymm ((eval_run_some_mono S z hle b).trans (by simp [h0])) zero_le

private theorem eval_runFrom_node_one_none {envSig : PortSig} {nodeSig : PushRole → PortSig}
    (S : TypedSystem envSig nodeSig) {ts : SchedulerState envSig nodeSig}
    {i : PushRole} {inp : PortInput (nodeSig i)} (st : SystemState S)
    (ho : ts.output = none) (ht : ts.token = .node i inp) (hh : i ∉ ts.halted) :
    (runFrom S 1 ts st).eval.map (fun x => x.1.output) = PMF.pure none := by
  rw [runFrom_succ_node S 0 ho ht hh]
  simp only [runFrom_zero, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  drop_uniform with o
  cases o.1 <;> exact congrArg PMF.pure ho

section ProbeHelpers

variable {NetQ NetR : Type} (π : Protocol 2 CommitmentInput CommitmentOutput NetQ NetR)
  (A : ExecAdversary 2 CommitmentInput CommitmentOutput NetQ NetR ROCommitRoutedQ ROCommitRoutedR)
  (C : Finset (Fin 2)) (q : ROCommitRoutedQ) (κ : ℕ)

private abbrev probeSys := ucTypedPushSystem π A C (roCommitProbeEnv q) κ

private theorem eval_exec_roCommitProbeEnv (z : List Bool) :
    (UC.exec π A C (roCommitProbeEnv q) κ z).eval = PMF.pure true := by
  rw [UC.exec, roCommitProbeEnv, Machine.run, Machine.link]
  simp only [Machine.runFrom_map, Functor.map_map, Prod.map_fst]
  rw [← map_bind, Machine.closeProgram_map, ProbComp.eval_map]
  exact PMF.map_const _ _

variable {π A C q κ}

private theorem eval_runFrom_adv_net_round (f : ℕ) {ts inp}
    {st : SystemState (probeSys π A C q κ)} {rq : RoutedNetQ 2 CommitmentInput NetQ} {sA'}
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : ts.halted = ∅)
    (hadv : ((probeSys π A C q κ).comp .adv).handle inp (st.node .adv) =
      pure (.emit .netQuery rq, sA'))
    (hcont : ∀ (rr : RoutedNetR CommitmentOutput NetR) (sP' : (π κ C).State),
      (runFrom (probeSys π A C q κ) f
        ((ts.stepNode (probeSys π A C q κ).wiring .adv (.emit .netQuery rq)).stepNode
          (probeSys π A C q κ).wiring .proto (.emit .netReply rr))
        ((st.updateNode .adv sA').updateNode .proto sP')).eval.map (fun x => x.1.output) =
          PMF.pure none) :
    (runFrom (probeSys π A C q κ) (f + 2) ts st).eval.map (fun x => x.1.output) =
      PMF.pure none := by
  let S := probeSys π A C q κ
  rw [runFrom_succ_node_of_pure S (f + 1) ho ht (by simp [hh]) hadv,
    runFrom_succ_node S f (ts := ts.stepNode S.wiring .adv (.emit .netQuery rq))
      (i := .proto) (input := ⟨.netQuery, rq⟩) ho rfl (by simp [hh])]
  obtain ⟨p, hp⟩ : ∃ p : ProbComp (RoutedNetR CommitmentOutput NetR × (S.comp .proto).State),
      (S.comp .proto).handle ⟨.netQuery, rq⟩ ((st.updateNode .adv sA').node .proto) =
        p >>= fun y => pure (.emit .netReply y.1, y.2) := ⟨_, rfl⟩
  rw [hp, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  drop_uniform with y
  rw [pure_bind]
  exact hcont y.1 y.2

private theorem eval_run_probe_of_adv (f : ℕ) (z : List Bool) {out : Option Bool}
    (hbody : ∀ (sA : (A κ C).State), sA ∈ (A κ C).init.eval.support → ∀ (sP : (π κ C).State),
      (runFrom (probeSys π A C q κ) f
        ((SchedulerState.initial z).stepEnv (probeSys π A C q κ).wiring (.emit .advQuery q))
        ⟨some ⟨.inr q, fun _ => pure true⟩,
          fun i => PushRole.casesOn i (UCAdvState.idle sA) sP⟩).eval.map (fun x => x.1.output) =
          PMF.pure out) :
    (run (probeSys π A C q κ) z (f + 1)).eval = PMF.pure out := by
  rw [eval_run]
  refine (PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans (PMF.bind_const _ (PMF.pure out))
  rw [eval_init_ucTypedPushSystem] at hst
  supp_cases hst with ⟨sA, hsA, sP, _, rfl⟩
  rw [runFrom_succ_env_of_pure (probeSys π A C q κ) f (d := .start z) rfl rfl
    (out := .emit .advQuery q) rfl]
  exact hbody sA hsA sP

end ProbeHelpers

/-- **Exact real-side one-query fuel sharpness (`ucPullBridgeFuel 1 1 = 5`).** On
`roCommitProbeEnv (.inl (0, .query))`, the real dummy run times out with probability `1` for
`fuel₁ < 5` and `0` at `5`, while `roCommitSim` answers `.inl _` purely and decides `true` by
`ucPullBridgeFuel 1 0 = 3`, giving advantage `1` for all `fuel₂ ≥ 3` (including equal fuel `4`). -/
theorem roCommit_typedPush_real_fuel_sharpness (saltBits outBits : ℕ → ℕ) (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : fuel₁ < ucPullBridgeFuel 1 1) (hfuel₂ : ucPullBridgeFuel 1 0 ≤ fuel₂) :
    let q : ROCommitRoutedQ := .inl (0, .query)
    let SR := ucTypedPushSystem (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C
      (roCommitProbeEnv q) κ
    let SI := ucTypedPushSystem fcom.toProtocol (roCommitSim saltBits outBits) C
      (roCommitProbeEnv q) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucPullBridgeFuel 1 1)).eval none = 0 ∧
      Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval = 1 := by
  dsimp only
  let q : ROCommitRoutedQ := .inl (0, .query)
  let SI := probeSys fcom.toProtocol (roCommitSim saltBits outBits) C q κ
  have hR := eval_run_eq_pure_none_of_le
    (probeSys (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) C q κ) z (f₀ := 4)
    (Nat.le_of_lt_succ hfuel₁) (eval_run_probe_of_adv 3 z fun _ _ _ =>
      eval_runFrom_adv_net_round 1 rfl rfl rfl rfl fun _ _ =>
        eval_runFrom_node_one_none _ _ rfl rfl (Finset.notMem_empty _))
  have h3 : (run SI z 3).eval = PMF.pure (some true) :=
    eval_run_probe_of_adv 2 z fun sA _ _ => by
      rw [runFrom_succ_node_of_pure SI 1 (i := .adv) (input := ⟨.advQuery, q⟩) rfl rfl
          (Finset.notMem_empty _) (out := .emit .advReply (.inl none)) (s' := .idle sA) rfl,
        runFrom_succ_env_of_pure SI 0 (d := .deliver ⟨.advReply, .inl none⟩) rfl rfl
          (out := .decide true) (e' := none) rfl,
        runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
      rfl
  dsimp only [probeSys, q] at hR
  refine ⟨by simp [hR], eval_run_ucTypedPushSystem_none_eq_zero _ _ C _ κ z
    (roCommitProbeEnv_isExtQueryBounded _ κ z) (Machine.isExtQueryBounded_id _) le_rfl, ?_⟩
  rw [show (exec (ucTypedPushSystem fcom.toProtocol (roCommitSim saltBits outBits) C
        (roCommitProbeEnv q) κ) z fuel₂).eval = (exec SI z 3).eval from
      eval_exec_eq_of_none_eq_zero SI z (by simp [h3]) hfuel₂,
    eval_exec, hR, eval_exec, h3, PMF.pure_map, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

/-- **Exact ideal-side one-query fuel sharpness for every nonempty `C`** (`{0, 1}` at `3`, `{1}` at
`5`, `{0}` at `7`): probing `roCommitSim` with `.readCommit` (`1 ∈ C`) or `.deliverCommit 0`
(`C = {0}`) times out for `fuel₂ < ucPullBridgeFuel 1 (roCommitSimExtQueries C)`, completes at the
threshold, and gives advantage `1` for all `fuel₁ ≥ 5` (including equal fuel `6` at `C = {0}`). -/
theorem roCommit_typedPush_ideal_fuel_sharpness (saltBits outBits : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : C.Nonempty) (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : ucPullBridgeFuel 1 1 ≤ fuel₁)
    (hfuel₂ : fuel₂ < ucPullBridgeFuel 1 (roCommitSimExtQueries C)) :
    let q : ROCommitRoutedQ :=
      if (1 : Fin 2) ∈ C then .inr (.inl .readCommit) else .inr (.inl (.deliverCommit 0))
    let SI := ucTypedPushSystem fcom.toProtocol (roCommitSim saltBits outBits) C
      (roCommitProbeEnv q) κ
    (run SI z fuel₂).eval none = 1 ∧
      (run SI z (ucPullBridgeFuel 1 (roCommitSimExtQueries C))).eval none = 0 ∧
      Game.advantage (exec (ucTypedPushSystem (roCommitProtocol saltBits outBits)
        (dummyAdversary 2 _ _) C (roCommitProbeEnv q) κ) z fuel₁).eval
        (exec SI z fuel₂).eval = 1 := by
  dsimp only
  set q : ROCommitRoutedQ :=
    if (1 : Fin 2) ∈ C then .inr (.inl .readCommit) else .inr (.inl (.deliverCommit 0))
  have hI : (run (probeSys fcom.toProtocol (roCommitSim saltBits outBits) C q κ) z fuel₂).eval =
      PMF.pure none := by
    rcases finset_fin2_cases C with rfl | rfl | rfl | rfl
    · exact absurd rfl hC.ne_empty
    · refine eval_run_eq_pure_none_of_le _ z (f₀ := 6)
        (Nat.le_of_lt_succ (by simpa [ucPullBridgeFuel, roCommitSimExtQueries] using hfuel₂))
        (eval_run_probe_of_adv 5 z fun sA hsA _ => ?_)
      obtain rfl : sA = {} := (PMF.mem_support_pure_iff _ _).mp hsA
      refine eval_runFrom_adv_net_round 3 rfl rfl rfl (rq := .inl (0, .commit false)) (by
          simp only [q, Finset.mem_singleton, one_ne_zero, ↓reduceIte, probeSys, ucTypedPushSystem,
            execSystem, ucAdvComp, roCommitSim, StateT.run]
          rfl) fun _ _ =>
        eval_runFrom_adv_net_round 1 rfl rfl rfl (rq := .inr .deliverCommit) rfl fun _ _ =>
          eval_runFrom_node_one_none _ _ rfl rfl (Finset.notMem_empty _)
    · refine eval_run_eq_pure_none_of_le _ z (f₀ := 4)
        (Nat.le_of_lt_succ (by simpa [ucPullBridgeFuel, roCommitSimExtQueries] using hfuel₂))
        (eval_run_probe_of_adv 3 z fun sA hsA _ => ?_)
      obtain rfl : sA = {} := (PMF.mem_support_pure_iff _ _).mp hsA
      refine eval_runFrom_adv_net_round 1 rfl rfl rfl (rq := .inr .query) (by
          simp only [q, Finset.mem_singleton, zero_ne_one, ↓reduceIte, probeSys, ucTypedPushSystem,
            execSystem, ucAdvComp, roCommitSim, StateT.run]
          rfl) fun _ _ =>
        eval_runFrom_node_one_none _ _ rfl rfl (Finset.notMem_empty _)
    · exact eval_run_eq_pure_none_of_le _ z (f₀ := 2)
        (Nat.le_of_lt_succ (by simpa [ucPullBridgeFuel, roCommitSimExtQueries] using hfuel₂))
        (eval_run_probe_of_adv 1 z fun _ _ _ =>
          eval_runFrom_node_one_none _ _ rfl rfl (Finset.notMem_empty _))
  dsimp only [probeSys] at hI
  have hZ := roCommitProbeEnv_isExtQueryBounded q κ z
  refine ⟨by simp [hI],
    eval_run_fcom_roCommitSim_typedPush_none_eq_zero saltBits outBits hZ le_rfl, ?_⟩
  rw [eval_exec_ucTypedPushSystem (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _)
      C _ κ z hZ (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_exec_roCommitProbeEnv, eval_exec, hI, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

/-- Under-fueling either side below its exact one-query `ucPullBridgeFuel` threshold (including
every equal fuel `3, 4, 5, 6`) refutes every one-call `ucWithinCalls` bound `ε κ 1 < 1`. -/
theorem not_roCommit_typedPush_indistinguishableWithin_of_fuel_lt (saltBits outBits : ℕ → ℕ)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → ℕ → ℝ≥0} {κ : ℕ} {z : List Bool}
    (hfuel : (fuel₁ κ z < ucPullBridgeFuel 1 1 ∧ ucPullBridgeFuel 1 0 ≤ fuel₂ κ z) ∨
      (ucPullBridgeFuel 1 1 ≤ fuel₁ κ z ∧ fuel₂ κ z < ucPullBridgeFuel 1 2)) (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (roCommitProtocol saltBits outBits) (dummyAdversary 2 _ _) fuel₁)
      (ucTypedPushGame fcom.toProtocol (roCommitSim saltBits outBits) fuel₂) ucWithinCalls ε := by
  intro hInd
  rcases hfuel with ⟨hf1, hf2⟩ | ⟨hf1, hf2⟩
  · have hle := hInd κ 1 ⟨∅, roCommitProbeEnv (.inl (0, .query)), z⟩
      (roCommitProbeEnv_isQueryBounded _ κ z)
    obtain ⟨_, _, hsep⟩ := roCommit_typedPush_real_fuel_sharpness saltBits outBits ∅ κ z hf1 hf2
    exact hε.not_ge (by simpa only [ucTypedPushGame, typedPushGame, hsep] using hle)
  · have hle := hInd κ 1 ⟨{0}, roCommitProbeEnv (.inr (.inl (.deliverCommit 0))), z⟩
      (roCommitProbeEnv_isQueryBounded _ κ z)
    obtain ⟨_, _, hsep⟩ := roCommit_typedPush_ideal_fuel_sharpness saltBits outBits
      (Finset.singleton_nonempty 0) κ z hf1 (by simpa [roCommitSimExtQueries] using hf2)
    simp only [Finset.mem_singleton, one_ne_zero, ↓reduceIte] at hsep
    exact hε.not_ge (by simpa only [ucTypedPushGame, typedPushGame, hsep] using hle)

/-! ### Closed non-vacuity witnesses -/

-- Exact simulator external-query budgets and closed zero-error concrete bounds at `id`.
private example :
    let D := dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR
    (∀ κ, (roCommitSim id id κ {0, 1}).IsExtQueryBounded 0 ∧
      ¬ (roCommitSim id id κ {1}).IsExtQueryBounded 0 ∧
      ¬ (roCommitSim id id κ ∅).IsExtQueryBounded 1) ∧
      Game.IndistinguishableWithin (ucTypedPushGame (roCommitProtocol id id) D fun _ _ => 5)
        (ucTypedPushGame fcom.toProtocol (roCommitSim id id) fun _ _ => 7)
        (fun κ (_ : Unit) test => ucWithinCalls κ 1 test) (fun _ _ => 0) ∧
      Game.IndistinguishableWithin (ucTypedPushGame (roCommitProtocol id id) D fun _ _ => 5)
        (ucTypedPushGame fcom.toProtocol (roCommitSim id id) fun _ _ => 3)
        (fun κ (_ : Unit) test => test.corrupted = {0, 1} ∧
          ProbOracleComp.IsQueryBounded (test.env κ test.aux) 1) 0 := by
  refine ⟨fun κ => ⟨(roCommitSim_isExtQueryBounded_iff id id κ {0, 1} 0).mpr (by decide),
    fun h => absurd ((roCommitSim_isExtQueryBounded_iff id id κ {1} 0).mp h) (by decide),
    fun h => absurd ((roCommitSim_isExtQueryBounded_iff id id κ ∅ 1).mp h) (by decide)⟩, ?_, ?_⟩
  · simpa [roCommitConcreteDummyError] using roCommit_typedPush_dummy_indistinguishableWithin id id
      (Within := fun κ (_ : Unit) test => ucWithinCalls κ 1 test) (qZ := fun _ _ => 1)
      (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 7) (fun _ _ _ h => h)
      (fun _ _ _ _ => by decide) fun _ _ test _ => by
        simp only [ucPullBridgeFuel, roCommitSimExtQueries]
        split_ifs <;> omega
  · exact roCommit_typedPush_corruptBoth_dummy_indistinguishableWithin id id (bZ := fun _ _ => 1)
      (fun _ _ _ h => h.1) (fun _ _ _ h => h.2) (fun _ _ _ _ => by decide)
      (fun _ _ _ _ => by decide)

-- Closed interactive `Profile.execCut` and strict-PPT witness (real fuel `5`, ideal fuel `7`).
private example :
    let Z := roCommitProbeEnv (.inr (.inl (.deliverCommit 0)))
    let R κ z := exec (ucTypedPushSystem (roCommitProtocol id id)
      (dummyAdversary 2 _ _) {0} Z κ) z 5
    let I κ z := exec (ucTypedPushSystem fcom.toProtocol (roCommitSim id id) {0} Z κ) z 7
    Computational.Close R I ∧ IsPPT encBool R ∧ IsPPT encBool I := by
  dsimp only
  let q : ROCommitRoutedQ := .inr (.inl (.deliverCommit 0))
  let iE := WordInterface.exec fcomPartyPort roCommitRealNetPort
  have hp : ROCommitParamsEfficient id id := ⟨.id', .id'⟩
  have hqPPT := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (roCommitRealNetPort.query q))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have hZppt : (roCommitProbeEnv q).IsPPT fcomPartyPort roCommitRealNetPort :=
    (hqPPT.bind_with (second := fun _ _ => pure true)
      (ComputableInPolyTime.const true).isOraclePPTOn).congr fun e _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [roCommitProbeEnv, map_eq_bind_pure_comp, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_pure, WordInterface.lowerQuery, bind_assoc, pure_bind,
          Function.comp_def, iE, WordInterface.exec, WordInterface.sum, WordInterface.net]
        rfl)
  have hT : (roCommitExecCutSource roCommitRealNetPort).Tests fcomPartyPort roCommitRealNetPort
      (dummyAdversary 2 _ _) {0} (roCommitProbeEnv q) :=
    ⟨hZppt, fun _ => (roCommitRealNetPort.query q).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  have hZb := roCommitProbeEnv_isExtQueryBounded q
  have hId : ∀ᶠ κ : ℕ in Filter.atTop, κ ≤ id κ := .of_forall fun _ => le_rfl
  exact ⟨((roCommit_typedPush_dummy_execCut hp hId hId).2 {0} _ hT).2 hZb
      (fun _ _ => by decide) (fun _ _ => by decide),
    isPPT_real_exec_roCommit_typedPush_execCut hp roCommitRealNetPort
      roCommitExecCutSource_eligible_dummy {0} hT hZb (fun _ => Machine.isExtQueryBounded_id _)
      (fun _ _ => by decide),
    isPPT_ideal_exec_roCommitSim_typedPush_execCut hp {0} hT hZb (fun _ _ => by decide)⟩

-- Closed equal-fuel sharpness contrast: equal fuels `4` and `6` both refute error `1 / 2`.
private example :
    let D := dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR
    ¬ Game.IndistinguishableWithin (ucTypedPushGame (roCommitProtocol id id) D fun _ _ => 4)
        (ucTypedPushGame fcom.toProtocol (roCommitSim id id) fun _ _ => 4)
        ucWithinCalls (fun _ _ => 1 / 2) ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame (roCommitProtocol id id) D fun _ _ => 6)
        (ucTypedPushGame fcom.toProtocol (roCommitSim id id) fun _ _ => 6)
        ucWithinCalls (fun _ _ => 1 / 2) :=
  ⟨not_roCommit_typedPush_indistinguishableWithin_of_fuel_lt id id (κ := 4) (z := [])
      (.inl (by decide)) (by norm_num),
    not_roCommit_typedPush_indistinguishableWithin_of_fuel_lt id id (κ := 4) (z := [])
      (.inr (by decide)) (by norm_num)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
