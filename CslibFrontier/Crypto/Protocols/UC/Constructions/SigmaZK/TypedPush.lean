/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.CorruptProver
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.HonestProver
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Repetition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Potential
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Typed-Push Lift of Commit-Challenge-First UC Sigma Zero-Knowledge

Original library infrastructure (no cited theorem, no hardness assumption) lifting two-party,
single-session, static-corruption `sigmaZKProtocol` realizing `fzkMembership` into
`ucTypedPushSystem`. `sigmaZKSim` makes 0 (`{0, 1}`), 1 (`∅`, `{1}`), or 2 (`{0}`) external queries
per activation, independent of `κ` and sampler costs; for `0 ∈ C`, `deliverResp` enters
`ZKVerifierState.done` once, saturating `compSim` even for unbounded `A`; and `fcomVal 1 E` is
mirrored locally, so `hybridSim S_com` adds zero external queries for any (even unbounded) `S_com`.

## Main definitions

* `sigmaZKSimExtQueries`, `sigmaZKCompSimExtQueries`, `sigmaZKPushError`: bare and saturated
  composed-simulator external-query bounds, and per-corruption-set statistical error.
* `sigmaZKCorruptProveAdv`: fuel-sharpness witness adversary (probed by `pushProbeEnv`).

## Main results

* `sigmaZKHybrid_isExtQueryBounded`, `sigmaZKSim_isExtQueryBounded`,
  `sigmaZKSim_isExtQueryBounded_iff`, `compSim_sigmaZKSim_isExtQueryBounded_of_corruptProver`,
  `compSim_sigmaZKSim_isExtQueryBounded`, `compSim_sigmaZKSim_hybridSim_isExtQueryBounded`:
  external-query budgets, exact characterization, one-shot saturation, and subroutine-simulator
  independence.
* `eval_exec_sigmaZK_corruptBoth_typedPush_eq`, `closeTo_run_sigmaZK_dummy_typedPush`,
  `closeTo_run_sigmaZK_typedPush`, `sigmaZK_typedPush_indistinguishableWithin`,
  `sigmaZK_compose_typedPush_indistinguishableWithin`, `eval_run_sigmaZKHonestEnv_typedPush`:
  exact both-corrupted equality, pointwise statistical closeness, concrete/composed lifts, and
  honest-run completeness.
* `sigmaZK_typedPush_close`, `sigmaZK_typedPush_dummy_execCut`, `sigmaZK_typedPush_execCut`:
  statistical asymptotic closeness and execution-capped lifts.
* `sigmaZK_typedPush_probe_fuel_sharpness`, `sigmaZK_typedPush_ideal_corruptProver_fuel_sharpness`:
  exact single-step fuel-timeout sharpness and advantage-1 truncation separations.

## Direct reuse and scope

* **Direct reuse:** pair `sigmaZKHybrid_polyBounded` (via `compose_polyBounded` and
  `fcomVal_polyBounded`), `sigmaZKSim_polyBounded`, and `fzkMembership_polyBounded` with
  `isQueryBounded_run_ucTypedPushSystem`, and external-query bounds with
  `eval_run_ucTypedPushSystem_none_eq_zero`. Derive `{0, 1}` `Computational.Close` via
  `Computational.Close.of_eval_eq`; lift `sigmaZK_indistinguishableWithin_dummy`,
  `sigmaZK_parallelRepetition_indistinguishableWithin`, or `sigmaZK_compose_indistinguishableWithin`
  via `ucTypedPushGame_indistinguishableWithin`; use `sigmaZKSecurity_const`,
  `sigmaZKSecurity_listRepetition`, and `listRepetitionParams_isPPT` for repetitions; transfer
  `isPPT_real_exec_sigmaZK_execCut`, `isPPT_ideal_exec_sigmaZK_dummy_execCut`, and
  `isPPT_ideal_exec_sigmaZK_execCut` via `IsPPT.congr` and `eval_exec_ucTypedPushSystem` (dropping
  `A`'s query bound when `0 ∈ C` via `compSim_sigmaZKSim_isExtQueryBounded_of_corruptProver`).
* **Boundaries:** embedded pull wrappers only (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`), not native
  push components; no ITM UC equivalence ([Canetti2020], [CanettiFischlin2001]). Inherits two-party,
  single-session, static corruption, authenticated `0 → 1` channel, ideal `fcomVal 1 E`, and
  language-membership `fzkMembership` (classical `∃ w, R w x`, no witness extraction);
  `sigmaZK_typedPush_execCut` retains `SigmaZKAdversaryAdmissible` (not `BoundedEmulation`) and
  `WordInterface.requestCost`. Sharpness is exact at `bZ = 1` for real (`5`), ideal `{0, 1}` (`3`),
  and ideal `{0}` `compSim` (`7`, `tA = 4`); from idle state, bare `sigmaZKSim` needs two
  zero-query setup calls, leaving setup slack for `0 ∉ C` and for `bZ ≥ 2` at `{0}`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001] (background).
* [R. Canetti, *Universally Composable Security*][Canetti2020] (background).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Tight component and composed-simulator budgets -/

/-- External queries per `sigmaZKSim` activation: `0` (`{0, 1}`), `2` (`{0}`), `1` (`0 ∉ C`). -/
@[expose] def sigmaZKSimExtQueries (C : Finset (Fin 2)) : ℕ :=
  if (0 : Fin 2) ∈ C then if (1 : Fin 2) ∈ C then 0 else 2 else 1

/-- Saturated external queries per `compSim (sigmaZKSim _ _) A` activation (`tA`-query `A`). -/
@[expose] def sigmaZKCompSimExtQueries (C : Finset (Fin 2)) (tA : ℕ) : ℕ :=
  if (0 : Fin 2) ∈ C then if (1 : Fin 2) ∈ C then 0 else min (2 * tA) 2 else tA

private theorem sigmaZK_sat_bound {ιI ιE : Type} {I : ιI → Type} {E' : ιE → Type}
    {M : Machine I E'} {C : Finset (Fin 2)} {tA : ℕ}
    (hmul : M.IsExtQueryBounded (tA * sigmaZKSimExtQueries C))
    (hsat : (0 : Fin 2) ∈ C → M.IsExtQueryBounded (sigmaZKSimExtQueries C)) :
    M.IsExtQueryBounded (sigmaZKCompSimExtQueries C tA) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simpa [sigmaZKCompSimExtQueries, sigmaZKSimExtQueries, h0, h1] using hsat h0
    · cases tA with
      | zero => simpa [sigmaZKCompSimExtQueries, h0, h1] using hmul
      | succ n => simpa [sigmaZKSimExtQueries, sigmaZKCompSimExtQueries, h0, h1,
          show min (2 * (n + 1)) 2 = 2 by omega] using hsat h0
  · simpa [sigmaZKCompSimExtQueries, sigmaZKSimExtQueries, h0] using hmul

section Budgets
variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)
  [DecidableEq X] [DecidableEq T] [DecidableEq Z]

/-- Unconditional per-activation external-query budget `2` for `sigmaZKHybrid cfg κ C` (at most two
`fcomVal 1 E` queries, on `deliverCommit`), independent of `κ` and sampler coin costs. -/
theorem sigmaZKHybrid_isExtQueryBounded [DecidableRel cfg.rel] (κ : ℕ) (C : Finset (Fin 2)) :
    (sigmaZKHybrid cfg κ C).IsExtQueryBounded 2 := by
  intro q ⟨p, v⟩
  have hq (x) : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := partySpec 2 (ValComInput E) (ValComOutput E)) x) 1 := .query x
  have hEC : ProbOracleComp.IsQueryBounded (ensureProverCommit cfg κ p) 1 := by
    cases p with
    | ready _ _ =>
      exact (hq _).bind_zero_right fun
        | none => .pure _ 0
        | some _ => ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
    | _ => exact .pure _ 1
  have hER : ProbOracleComp.IsQueryBounded (ensureProverResp cfg κ p) 1 := by
    cases p with
    | sentCommit _ _ _ _ =>
      exact (hq _).bind_zero_right fun r => by rcases r with _ | (_ | _) <;> exact .pure _ 0
    | _ => exact .pure _ 1
  rcases q with ⟨_, inp⟩ | oq <;> dsimp only [sigmaZKHybrid, StateT.run]
  · split_ifs <;> try exact .pure _ 2
    · cases inp <;> cases p <;> try exact .pure _ 2
      dsimp only
      split_ifs <;> exact .pure _ 2
    · cases inp <;> rcases v with _ | _ | _ | (_ | _) <;> exact .pure _ 2
  · by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      cases oq <;> simp only [h0, h1, ↓reduceIte] <;> try exact .pure _ 2
    all_goals try exact hEC.bind_pure.mono (by decide)
    all_goals try exact hER.bind_pure.mono (by decide)
    all_goals cases v <;> try exact .pure _ 2
    all_goals dsimp only
    all_goals try exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (hq _).bind_pure.mono (by decide)
    · exact (hq _).bind_pure.mono (by decide)
    · exact hEC.bind (m := 1) fun _ => by
        split_ifs <;> first | exact (hq _).bind_pure | exact .pure _ 1
    · exact (hER.bind_zero_right fun _ => by split_ifs <;> exact .pure _ 0).mono (by decide)

variable (simComp : ℕ → X → E → ProbComp (T × Z))

/-- Unconditional per-activation external-query budget `sigmaZKSimExtQueries C` for `sigmaZKSim`,
independent of `κ` and of `sampleChallenge` / `simComp` coin-draw costs. -/
theorem sigmaZKSim_isExtQueryBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (sigmaZKSim cfg simComp κ C).IsExtQueryBounded (sigmaZKSimExtQueries C) := by
  intro q s
  have hq (bq) : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := FzkMembershipNetSpec X W) bq) 1 := .query bq
  have hET : ProbOracleComp.IsQueryBounded (simEnsureTranscript (W := W) simComp κ s) 1 := by
    dsimp only [simEnsureTranscript]
    rcases s.simTranscript with _ | ⟨_, _, _⟩ <;> try exact .pure _ 1
    rcases s.fcom with _ | ⟨e, _⟩ <;> try exact .pure _ 1
    dsimp only
    split_ifs <;> try exact .pure _ 1
    refine ((hq _).bind_zero_right fun r => by cases r <;> exact .pure _ 0).bind_zero_right
      fun ox => ?_
    cases ox with
    | none => exact .pure _ 0
    | some _ => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  rcases q with ⟨_, _⟩ | (oq | _) <;> try exact .pure _ _
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    cases oq <;> simp only [sigmaZKSim, sigmaZKSimExtQueries, StateT.run, h0, h1, ↓reduceIte] <;>
    try exact .pure _ _
  all_goals try exact hET.bind_pure
  all_goals cases s.verifier <;> try exact .pure _ _
  all_goals dsimp only
  all_goals try exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
  · split_ifs <;> try exact .pure _ _
    exact (hq _).bind fun _ => (hq _).bind_pure
  · exact hET.bind_zero_right fun _ => by split_ifs <;> exact .pure _ 0
  · split_ifs <;> try exact .pure _ _
    exact (hq _).bind_pure

/-- Exact per-activation external-query characterization of `sigmaZKSim` (`hacc` is necessary at
`C = {0}`: an always-rejecting verifier makes `0` external queries). -/
theorem sigmaZKSim_isExtQueryBounded_iff (κ : ℕ) (C : Finset (Fin 2)) (q : ℕ)
    (hacc : C = {0} → ∃ x t e z, (cfg.proto κ).Accepts x t e z) :
    (sigmaZKSim cfg simComp κ C).IsExtQueryBounded q ↔ sigmaZKSimExtQueries C ≤ q := by
  refine ⟨fun h => ?_, (sigmaZKSim_isExtQueryBounded cfg simComp κ C).mono⟩
  by_contra hlt
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp [sigmaZKSimExtQueries, h0, h1] at hlt
    · obtain ⟨x, t, e, z, hv⟩ := hacc (by
        rcases finset_fin2_cases C with rfl | rfl | rfl | rfl <;> simp_all)
      simp only [sigmaZKSimExtQueries, h0, h1, ↓reduceIte, not_le] at hlt
      have hb := (h (.inr (.inl (.deliverResp z))) { verifier := .opened e x t }).mono
        (Nat.le_of_lt_succ hlt)
      simp only [sigmaZKSim, StateT.run, h0, h1, show (cfg.proto κ).verify x t e z = true from hv,
        ↓reduceIte] at hb
      exact ProbOracleComp.not_isQueryBounded_zero_of_query_bind
        ((OracleComp.IsCostBounded.liftBind_iff.mp hb).2 (.inl none))
  · simp only [sigmaZKSimExtQueries, h0, ↓reduceIte, not_le, Nat.lt_one_iff] at hlt
    subst hlt
    obtain ⟨e, _⟩ := (cfg.sampleChallenge κ).eval.support_nonempty
    have hb := h (.inr (.inl .readCommit)) { fcom := .committed e true }
    simp only [sigmaZKSim, simEnsureTranscript, pollFzkMembership, ValComState.committed,
      StateT.run, h0, ↓reduceIte, bind_assoc] at hb
    exact ProbOracleComp.not_isQueryBounded_zero_of_query_bind hb

private theorem runFrom_sigmaZKSim_corruptProver {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) {α : Type}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z))) α)
    (s : (sigmaZKSim cfg simComp κ C).State) :
    ProbOracleComp.IsQueryBounded ((sigmaZKSim cfg simComp κ C).runFrom prog s)
      (sigmaZKSimExtQueries C) := by
  let pot (st : SigmaZKSimState X T E Z) : ℕ :=
    if (1 : Fin 2) ∈ C then 0 else match st.verifier with | .done _ => 0 | _ => 2
  refine (ProbOracleComp.isQueryBounded_run_interpret_of_potential (σ := SigmaZKSimState X T E Z)
      (handler := (sigmaZKSim cfg simComp κ C).handle) pot (fun q st k hk => ?_) prog s).mono ?_
  · rcases q with ⟨_, _⟩ | (oq | _) <;> try exact hk _
    by_cases h1 : (1 : Fin 2) ∈ C
    · cases oq <;> simp only [sigmaZKSim, h0, h1, ↓reduceIte] <;> exact hk _
    · cases oq <;> simp only [sigmaZKSim, h0, h1, ↓reduceIte] <;> try exact hk _
      all_goals cases hv : st.verifier <;> dsimp only <;> try exact hk _
      · rw [bind_assoc]
        exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
          (hk _).mono (by simp [pot, h1, hv])
      · exact (hk _).mono (by simp [pot, h1, hv])
      · split_ifs
        · simp only [pot, h1, hv, ↓reduceIte]
          exact ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ =>
            ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
              (hk _).mono (by simp [pot, h1])
        · exact (hk _).mono (by simp [pot, h1, hv])
  · dsimp only [pot, sigmaZKSimExtQueries]
    simp only [h0, ↓reduceIte]
    split_ifs <;> cases s.verifier <;> simp

/-- **One-shot saturation (`0 ∈ C`):** `compSim (sigmaZKSim cfg simComp) A κ C` makes at most
`sigmaZKSimExtQueries C` external queries per activation, even for query-unbounded `A`. -/
theorem compSim_sigmaZKSim_isExtQueryBounded_of_corruptProver {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) :
    (compSim (sigmaZKSim cfg simComp) A κ C).IsExtQueryBounded (sigmaZKSimExtQueries C) :=
  fun _ ⟨_, sS⟩ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (runFrom_sigmaZKSim_corruptProver cfg simComp h0 _ sS)

/-- Saturated external-query bound `sigmaZKCompSimExtQueries C tA` for `compSim`, strictly
tightening `tA * sigmaZKSimExtQueries C` when `C = {0}` and `2 ≤ tA`. -/
theorem compSim_sigmaZKSim_isExtQueryBounded {AdvQ AdvR : Type}
    {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR}
    {κ tA : ℕ} {C : Finset (Fin 2)} (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (sigmaZKSim cfg simComp) A κ C).IsExtQueryBounded (sigmaZKCompSimExtQueries C tA) :=
  sigmaZK_sat_bound (hA.comp (sigmaZKSim_isExtQueryBounded cfg simComp κ C))
    (compSim_sigmaZKSim_isExtQueryBounded_of_corruptProver cfg simComp A κ)

/-- **Subroutine-simulator independence:** `compSim (sigmaZKSim cfg simComp) (hybridSim S_com)`
stays within `sigmaZKSimExtQueries C` for every (even query-unbounded) `S_com`. -/
theorem compSim_sigmaZKSim_hybridSim_isExtQueryBounded {NQ NR : Type}
    (S_com : Adversary 2 (RoutedNetQ 2 (ValComInput E) NQ) (RoutedNetR (ValComOutput E) NR)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E)))) (κ : ℕ) (C : Finset (Fin 2)) :
    (compSim (sigmaZKSim cfg simComp) (hybridSim S_com) κ C).IsExtQueryBounded
      (sigmaZKSimExtQueries C) := by
  intro q ⟨sC, sS⟩
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  have hsub : ∀ {α : Type} (prog : ProbOracleComp (netSpec
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E)))) α)
      (st : (sigmaZKSim cfg simComp κ C).State),
      ProbOracleComp.IsQueryBounded ((sigmaZKSim cfg simComp κ C).runFrom
        (liftSubNet (In := ZKInput X W) (Out := ZKOutput X)
          (NetQ := SigmaZKNetQ X T Z) (NetR := SigmaZKNetR X T Z) prog) st) 0 := by
    intro _ prog
    induction prog using OracleComp.induction with
    | pure _ => exact fun _ => .pure _ 0
    | query_bind u _ ih =>
      intro st
      rw [PFunctor.FreeM.bind_eq_bind]
      rcases u with k | _
      · simp only [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.sumHandler]
        rw [← PFunctor.FreeM.bind_eq_bind, UC.machine_runFrom_sample]
        exact ProbOracleComp.isCostBounded_sample_bind fun a => ih a st
      · simp only [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_query,
          bind_map_left, queryNet]
        exact ih _ _
  have hfwd (rq) : ProbOracleComp.IsQueryBounded ((sigmaZKSim cfg simComp κ C).runFrom
      ((StateT.lift (outerReply (OuterR₁ := RoutedNetR (ValComOutput E) NR) <$>
        queryNet rq)).run sC) sS) (sigmaZKSimExtQueries C) := by
    simp only [StateT.run_lift, bind_map_left, queryNet, Machine.runFrom_bind,
      Machine.runFrom_query]
    exact (sigmaZKSim_isExtQueryBounded cfg simComp κ C rq sS).bind_zero_right fun _ => .pure _ 0
  rcases q with p | oq | _
  · exact hfwd (.inl p)
  · exact hfwd (.inr (.inl oq))
  · exact (hsub _ sS).mono (Nat.zero_le _)
end Budgets

/-! ### 2. Exact transfer, concrete security, vertical composition, and completeness -/

/-- Per-corruption-set statistical error: `0` (`{0, 1}`), `α` (`{0}`), `δ` (`0 ∉ C`). -/
@[expose] def sigmaZKPushError (δ α : ℝ≥0) (C : Finset (Fin 2)) : ℝ≥0 :=
  if (0 : Fin 2) ∈ C then if (1 : Fin 2) ∈ C then 0 else α else δ

section ConcreteSecurity
variable {W X T E Z AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
  [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
  (simComp : ℕ → X → E → ProbComp (T × Z))
  (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
    (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
  (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
  (Zdummy : Environment 2 (ZKInput X W) (ZKOutput X)
    (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
    (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))

/-- Exact output-distribution equality at `C = {0, 1}` (no `SigmaZKSecurity`, ideal fuel
`ucPullBridgeFuel bZ 0`). Get `UC.Computational.Close` via `UC.Computational.Close.of_eval_eq`. -/
theorem eval_exec_sigmaZK_corruptBoth_typedPush_eq (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Zenv κ z) bZ)
    (hA : (A κ {0, 1}).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ 0 ≤ fuel₂) :
    (exec (ucTypedPushSystem (sigmaZKProtocol cfg) A {0, 1} Zenv κ) z fuel₁).eval =
      (exec (ucTypedPushSystem (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg simComp) A) {0, 1} Zenv κ) z fuel₂).eval := by
  have hS : (compSim (sigmaZKSim cfg simComp) A κ {0, 1}).IsExtQueryBounded 0 := by
    simpa [sigmaZKSimExtQueries] using compSim_sigmaZKSim_isExtQueryBounded_of_corruptProver
      cfg simComp A κ (C := {0, 1}) (by decide)
  rw [eval_exec_ucTypedPushSystem _ _ {0, 1} Zenv κ z hZ hA hfuel₁,
    eval_exec_ucTypedPushSystem _ _ {0, 1} Zenv κ z hZ hS hfuel₂, exec_eq_exec_dummy, exec_compSim]
  exact Game.advantage_eq_zero_iff.mp
    (SigmaZKInternal.advantage_sigmaZK_C01 cfg κ (absorbAdversary {0, 1} A Zenv) z)

section Pointwise
variable {δ α : ℝ≥0} (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) {bZ fuel₁ fuel₂ : ℕ}
  (hHonest : (0 : Fin 2) ∉ C → (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ) ∧
    ∀ w x, cfg.rel w x → ∀ e, CloseTo ((cfg.proto κ).transcript w x e) (simComp κ x e).eval δ)
  (hSound : C = {0} → (∃ extract, (cfg.proto κ).SpecialSoundness cfg.rel extract) ∧
    ∀ e, (cfg.sampleChallenge κ).eval e ≤ α)
include hHonest hSound

private theorem advantage_sigmaZK_dummy_le_pushError :
    UC.advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 _ _) (sigmaZKSim cfg simComp) C Zdummy κ z ≤ sigmaZKPushError δ α C := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rcases finset_fin2_cases C with rfl | rfl | rfl | rfl <;> simp at h0
    · obtain ⟨hs, ha⟩ := hSound rfl
      simpa [sigmaZKPushError] using SigmaZKInternal.advantage_sigmaZK_C0 cfg
        (α := fun _ => α) κ hs ha Zdummy z
    · simp [sigmaZKPushError, SigmaZKInternal.advantage_sigmaZK_C01]
  · obtain ⟨hc, hh⟩ := hHonest h0
    simpa [sigmaZKPushError, h0] using SigmaZKInternal.advantage_sigmaZK_honestProver cfg
      (δ := fun _ => δ) κ C h0 hc hh Zdummy z

/-- Pointwise-at-`κ` `CloseTo` bound on `TypedPush.run` (timeouts included) for `dummyAdversary`
against bare `sigmaZKSim`, with guarded premises and separate tight fuels. -/
theorem closeTo_run_sigmaZK_dummy_typedPush
    (hZ : ProbOracleComp.IsQueryBounded (Zdummy κ z) bZ) (hfuel₁ : ucPullBridgeFuel bZ 1 ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (sigmaZKSimExtQueries C) ≤ fuel₂) :
    CloseTo
      (run (ucTypedPushSystem (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) C Zdummy κ) z fuel₁).eval
      (run (ucTypedPushSystem (fzkMembership cfg.rel).toProtocol
        (sigmaZKSim cfg simComp) C Zdummy κ) z fuel₂).eval (sigmaZKPushError δ α C) := by
  rw [eval_run_ucTypedPushSystem _ (dummyAdversary 2 _ _) C Zdummy κ z hZ
      (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_run_ucTypedPushSystem _ _ C Zdummy κ z hZ
      (sigmaZKSim_isExtQueryBounded cfg simComp κ C) hfuel₂]
  exact (Game.closeTo_iff_advantage_le.mpr
    (advantage_sigmaZK_dummy_le_pushError cfg simComp Zdummy C κ z hHonest hSound)).map some

/-- Pointwise-at-`κ` `CloseTo` bound on `TypedPush.run` (timeouts included) for any
`tA`-external-query `A` against `compSim (sigmaZKSim cfg simComp) A`, with saturated ideal fuel. -/
theorem closeTo_run_sigmaZK_typedPush {tA : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Zenv κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (sigmaZKCompSimExtQueries C tA) ≤ fuel₂) :
    CloseTo (run (ucTypedPushSystem (sigmaZKProtocol cfg) A C Zenv κ) z fuel₁).eval
      (run (ucTypedPushSystem (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg simComp) A) C Zenv κ) z fuel₂).eval (sigmaZKPushError δ α C) := by
  rw [eval_run_ucTypedPushSystem _ _ C Zenv κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem _ _ C Zenv κ z hZ
      (compSim_sigmaZKSim_isExtQueryBounded cfg simComp hA) hfuel₂]
  refine (Game.closeTo_iff_advantage_le.mpr ?_).map some
  rw [exec_eq_exec_dummy, exec_compSim]
  exact advantage_sigmaZK_dummy_le_pushError cfg simComp (absorbAdversary C A Zenv) C κ z
    hHonest hSound
end Pointwise

section Within
variable {Resource : Type*} {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
  (hsec : SigmaZKSecurity cfg simComp δ α)
  {Within : ℕ → Resource → UCTest 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR → Prop}
  {bZ : ℕ → Resource → ℕ} {tA : ℕ → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
  (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
  (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ t.aux)
  (hfuel₂ : ∀ κ r t, Within κ r t →
    ucPullBridgeFuel (bZ κ r) (sigmaZKCompSimExtQueries t.corrupted (tA κ)) ≤ fuel₂ κ t.aux)
include hsec hZ hfuel₁ hfuel₂

/-- Concrete `Game.IndistinguishableWithin` lift for general `A` vs `compSim (sigmaZKSim _ _) A`
using only external-query bounds and saturated ideal fuel `sigmaZKCompSimExtQueries`. -/
theorem sigmaZK_typedPush_indistinguishableWithin
    (hA : ∀ κ r t, Within κ r t → (A κ t.corrupted).IsExtQueryBounded (tA κ)) :
    Game.IndistinguishableWithin (ucTypedPushGame (sigmaZKProtocol cfg) A fuel₁)
      (ucTypedPushGame (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg simComp) A) fuel₂) Within (fun κ _ => max (δ κ) (α κ)) :=
  ucTypedPushGame_indistinguishableWithin (sigmaZK_indistinguishableWithin cfg hsec A)
    (fun κ r t hw => ⟨_, _, hZ κ r t hw, hA κ r t hw, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨_, _, hZ κ r t hw,
      compSim_sigmaZKSim_isExtQueryBounded cfg simComp (hA κ r t hw), hfuel₂ κ r t hw⟩)

/-- Concrete vertical `fcomVal 1 E` composition in `ucTypedPushGame` under pure external-query
bounds: no private-coin bounds on `cfg`, `A'`, or `test.env`, and **no query bound** on `S_com`.
Absorbs `sigmaZKHybrid` at factor `2` and keeps ideal fuel at `sigmaZKCompSimExtQueries`. -/
theorem sigmaZK_compose_typedPush_indistinguishableWithin {NQ NR : Type} {ε_com : ℕ → ℕ → ℝ≥0}
    {π_com : Protocol 2 (ValComInput E) (ValComOutput E) NQ NR}
    (S_com : Adversary 2 (RoutedNetQ 2 (ValComInput E) NQ) (RoutedNetR (ValComOutput E) NR)
      (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))))
    (hcom : Game.IndistinguishableWithin (ucDummyGame π_com) (ucGame (fcomVal 1 E).toProtocol S_com)
      (fun κ q t => ProbOracleComp.IsQueryBounded (t.env κ t.aux) q) ε_com)
    (A' : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKNetQ X T Z ⊕ RoutedNetQ 2 (ValComInput E) NQ)
      (SigmaZKNetR X T Z ⊕ RoutedNetR (ValComOutput E) NR) AdvQ AdvR)
    (hA : ∀ κ r t, Within κ r t → (A' κ t.corrupted).IsExtQueryBounded (tA κ)) :
    Game.IndistinguishableWithin (ucTypedPushGame (compose (sigmaZKHybrid cfg) π_com) A' fuel₁)
      (ucTypedPushGame (fzkMembership cfg.rel).toProtocol
        (compSim (compSim (sigmaZKSim cfg simComp) (hybridSim S_com)) A') fuel₂)
      Within (fun κ r => ε_com κ (2 * (max (tA κ) 1 * bZ κ r)) + max (δ κ) (α κ)) := by
  have hwrap (κ : ℕ) (C : Finset (Fin 2)) :
      (routeCorrupt C (hybridWrap (NQ := RoutedNetQ 2 (ValComInput E) NQ)
        (NR := RoutedNetR (ValComOutput E) NR) (sigmaZKHybrid cfg κ C))).IsExtQueryBounded 2 := by
    have hH := sigmaZKHybrid_isExtQueryBounded cfg κ C
    have hw (q) (s : (sigmaZKHybrid cfg κ C).State) :
        ProbOracleComp.IsQueryBounded (((hybridWrap (NQ := RoutedNetQ 2 (ValComInput E) NQ)
          (NR := RoutedNetR (ValComOutput E) NR) (sigmaZKHybrid cfg κ C)).handle q).run s) 2 := by
      rcases q with p | oq | sq
      · exact Machine.isExtQueryBounded_liftLeftProgram _ (hH (.inl p) s)
      · rw [hybridWrap_handle_inr_inl]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (Machine.isExtQueryBounded_liftLeftProgram _ (hH (.inr oq) s))
      · rw [hybridWrap_handle_inr_inr]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((ProbOracleComp.IsQueryBounded.query (Sum.inr sq)).mono (by decide))
    intro q s
    rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
    · by_cases hi : i ∈ C <;> simp only [routeCorrupt, hi, ↓reduceIte, StateT.run]
      · exact .pure _ 2
      · exact hw (.inl (i, inp)) s
    · by_cases hi : i ∈ C <;> simp only [routeCorrupt, routeNet, hi, ↓reduceIte]
      · exact (hw (.inl (i, inp)) s).bind_pure
      · exact .pure _ 2
    · exact (hw (.inr nq) s).bind_pure
  have hEm := compSim_indistinguishableWithin_of_transfer
    (mapRes := fun κ r => max (tA κ) 1 * bZ κ r) A'
    (fun κ r t hw => Machine.isExtQueryBounded_link
      (Machine.isExtQueryBounded_liftRight _ (hA κ r t hw)) (hZ κ r t hw))
    ((compose_dummy_indistinguishableWithin_of_transfer (ρ := sigmaZKHybrid cfg)
      (WithinOut := fun κ q t => ProbOracleComp.IsQueryBounded (t.env κ t.aux) q)
      (mapRes := fun _ q => 2 * q)
      (fun κ _ t ht => Machine.isExtQueryBounded_link (hwrap κ t.corrupted) ht) hcom).trans
      (sigmaZK_indistinguishableWithin cfg hsec (hybridSim S_com)))
  refine ucTypedPushGame_indistinguishableWithin hEm
    (fun κ r t hw => ⟨_, _, hZ κ r t hw, hA κ r t hw, hfuel₁ κ r t hw⟩)
    fun κ r t hw => ⟨_, _, hZ κ r t hw, sigmaZK_sat_bound
      ((hA κ r t hw).comp (compSim_sigmaZKSim_hybridSim_isExtQueryBounded cfg simComp S_com κ _))
      (fun h0 q ⟨sA, sC, sS⟩ => (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_), hfuel₂ κ r t hw⟩
  change ProbOracleComp.IsQueryBounded (((hybridSim S_com κ t.corrupted).comp
    (sigmaZKSim cfg simComp κ t.corrupted)).runFrom
      (((A' κ t.corrupted).handle q).run sA) (sC, sS)) _
  rw [Machine.runFrom_comp]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (runFrom_sigmaZKSim_corruptProver cfg simComp h0 _ sS)
end Within

/-- Honest-run completeness of `sigmaZKProtocol cfg` in `ucTypedPushSystem` (`C = ∅`) at sufficient
fuel `ucPullBridgeFuel 9 1 = 37` (2 of the 9 queries in `sigmaZKHonestEnv` are party queries). -/
theorem eval_run_sigmaZKHonestEnv_typedPush (κ : ℕ) {w : W} {x : X} (hR : cfg.rel w x)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (hcomp : ∀ e ∈ (cfg.sampleChallenge κ).eval.support,
      ∀ tz ∈ ((cfg.proto κ).transcript w x e).support, (cfg.proto κ).Accepts x tz.1 e tz.2)
    (aux : List Bool) {fuel : ℕ} (hfuel : ucPullBridgeFuel 9 1 ≤ fuel) :
    (run (ucTypedPushSystem (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) ∅
      (sigmaZKHonestEnv x w) κ) aux fuel).eval = PMF.pure (some true) := by
  have hZ : ProbOracleComp.IsQueryBounded
      (sigmaZKHonestEnv (T := T) (E := E) (Z := Z) x w κ aux) 9 := by
    dsimp only [sigmaZKHonestEnv]
    repeat' first | exact .pure _ _ | split
                  | refine ProbOracleComp.isCostBounded_query_bind fun _ => ?_
  rw [eval_run_ucTypedPushSystem _ (dummyAdversary 2 _ _) ∅ _ κ aux hZ
      (Machine.isExtQueryBounded_id _) hfuel,
    eval_exec_sigmaZKHonestEnv cfg κ hR hcom hcomp aux, PMF.pure_map]
end ConcreteSecurity

/-! ### 3. Asymptotic `Computational.Close` and `Profile.execCut` lifts -/

section Asymptotic
variable {W X T E Z AdvQ AdvR : Type} (cfg : SigmaZKParams W X T E Z)
  [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
  {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
  (hsec : SigmaZKSecurity cfg simComp δ α) (hδ : Negligible δ) (hα : Negligible α)
  (A : ExecAdversary 2 (ZKInput X W) (ZKOutput X)
    (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) AdvQ AdvR)
include hsec hδ hα

/-- Statistical `UC.Computational.Close` lift (no `IsPPT`, `Decoder`, or admissibility). For
`{0, 1}`, apply `Close.of_eval_eq` to `eval_exec_sigmaZK_corruptBoth_typedPush_eq`. -/
theorem sigmaZK_typedPush_close (C : Finset (Fin 2))
    (Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR)
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Zenv κ z) (bZ κ z))
    (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hfuel₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (sigmaZKCompSimExtQueries C (tA κ)) ≤ fuel₂ κ z) :
    Computational.Close
      (fun κ z => exec (ucTypedPushSystem (sigmaZKProtocol cfg) A C Zenv κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem (fzkMembership cfg.rel).toProtocol
        (compSim (sigmaZKSim cfg simComp) A) C Zenv κ) z (fuel₂ κ z)) :=
  (Computational.Close.of_eval_eq fun κ z =>
    eval_exec_ucTypedPushSystem _ A C Zenv κ z (hZ κ z) (hA κ) (hfuel₁ κ z)).trans <|
    (show Computational.Close (UC.exec (sigmaZKProtocol cfg) A C Zenv)
        (UC.exec (fzkMembership cfg.rel).toProtocol (compSim (sigmaZKSim cfg simComp) A) C Zenv)
      from fun draw _ => by negligible using advantage_sigmaZK_sampled_le cfg hsec A C Zenv draw
    ).trans <| Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem _ _ C Zenv κ z (hZ κ z)
        (compSim_sigmaZKSim_isExtQueryBounded cfg simComp (hA κ)) (hfuel₂ κ z)).symm

variable {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
  (decX : Decoder encX) (decW : Decoder encW) (decT : Decoder encT)
  (decE : Decoder encE) (decZ : Decoder encZ) (hppt : cfg.IsPPT simComp encX encT encE encZ)
include hppt

/-- `Profile.execCut`-hardened dummy-adversary lift (no `[Finite X]`) with tight fuels. -/
theorem sigmaZK_typedPush_dummy_execCut :
    let realP := sigmaZKRealNetPort decX decW decT decE decZ
    let tgt := sigmaZKExecCutTarget decX decW realP cfg.rel
    tgt.Eligible realP (sigmaZKSim cfg simComp) ∧
      ∀ C Zenv, (sigmaZKExecCutSource decX decW decT decE decZ realP).Tests
          (zkPartyPort decX decW) realP (dummyAdversary 2 _ _) C Zenv →
        tgt.Tests (zkPartyPort decX decW) realP (sigmaZKSim cfg simComp) C Zenv ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Zenv κ z) (bZ κ z)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (sigmaZKSimExtQueries C) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem (sigmaZKProtocol cfg)
                (dummyAdversary 2 _ _) C Zenv κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fzkMembership cfg.rel).toProtocol
                (sigmaZKSim cfg simComp) C Zenv κ) z (fuel₂ κ z)) := by
  have hw := sigmaZK_execCut_dummy_witness cfg decX decW decT decE decZ hppt hsec hδ hα
  exact ⟨hw.eligible, fun C Zenv hT => ⟨hw.carry C Zenv hT, fun hZ hf1 hf2 =>
    (Computational.Close.of_eval_eq fun κ z => eval_exec_ucTypedPushSystem _ (dummyAdversary 2 _ _)
      C Zenv κ z (hZ κ z) (Machine.isExtQueryBounded_id _) (hf1 κ z)).trans <|
      (hw.close C Zenv hT).trans <| Computational.Close.of_eval_eq fun κ z =>
        (eval_exec_ucTypedPushSystem _ _ C Zenv κ z (hZ κ z)
          (sigmaZKSim_isExtQueryBounded cfg simComp κ C) (hf2 κ z)).symm⟩⟩

/-- `Profile.execCut`-hardened admissible-adversary lift (retains `SigmaZKAdversaryAdmissible` and
`requestCost`; no `[Finite X]`, not `BoundedEmulation`) with saturated ideal fuel. -/
theorem sigmaZK_typedPush_execCut (control : WordPort AdvQ AdvR)
    (hA : (sigmaZKExecCutSource decX decW decT decE decZ control).Eligible control A) :
    let tgt := sigmaZKExecCutTarget decX decW control cfg.rel
    let S := compSim (sigmaZKSim cfg simComp) A
    tgt.Eligible control S ∧
      ∀ C Zenv, (sigmaZKExecCutSource decX decW decT decE decZ control).Tests
          (zkPartyPort decX decW) control A C Zenv →
        tgt.Tests (zkPartyPort decX decW) control S C Zenv ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Zenv κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (sigmaZKCompSimExtQueries C (tA κ)) ≤ fuel₂ κ z) →
            Computational.Close
              (fun κ z => exec (ucTypedPushSystem (sigmaZKProtocol cfg) A C Zenv κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (fzkMembership cfg.rel).toProtocol S C Zenv κ)
                z (fuel₂ κ z)) := by
  have hw := sigmaZK_execCut_witness cfg decX decW decT decE decZ control hppt hsec hδ hα A hA
  exact ⟨hw.eligible, fun C Zenv hT => ⟨hw.carry C Zenv hT,
    sigmaZK_typedPush_close cfg hsec hδ hα A C Zenv⟩⟩
end Asymptotic

/-! ### 4. Exact single-step fuel-timeout sharpness and truncation separations -/

/-- Stateless 4-query adversary driving a full corrupted-prover round in one activation. -/
@[expose] def sigmaZKCorruptProveAdv {W X T E Z : Type} (x : X) (t : T) (resp : E → Z) :
    ExecAdversary 2 (ZKInput X W) (ZKOutput X)
      (SigmaZKFullNetQ X T E Z) (SigmaZKFullNetR X T E Z) Unit Unit := fun _ _ =>
  { State := PUnit, init := pure PUnit.unit
    handle := fun _ _ => do
      let _ ← ProbOracleComp.query (.inr (.inl .initChallenge))
      let _ ← ProbOracleComp.query (.inr (.inl (.deliverCommit x t)))
      match ← ProbOracleComp.query (.inr (.inr (.inr .query))) with
      | .inr (.inr (.inr (some (.opened e)))) =>
        let _ ← ProbOracleComp.query (.inr (.inl (.deliverResp (resp e))))
        return ((), PUnit.unit)
      | _ => return ((), PUnit.unit) }

private theorem sigmaZK_advance_sample_bind {W X α β : Type} (p : ProbComp α)
    (k : α → ProbOracleComp (FzkMembershipNetSpec X W) β) :
    UC.advance (ProbOracleComp.sample p >>= k) = p >>= fun a => UC.advance (k a) := by
  induction p using OracleComp.induction with
  | pure _ => rfl
  | query_bind n _ ih =>
    rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, bind_assoc, bind_assoc]
    exact bind_congr (m := ProbComp) (x := ProbComp.unifFin n) ih

private theorem timeout_and_advantage_one {e₁ e₂ : PortSig} {n₁ n₂ : PushRole → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} (z : List Bool) {f₁ f₁₀ f₂₀ f₂ : ℕ}
    (h1 : f₁ ≤ f₁₀) (h2 : f₂₀ ≤ f₂) (h0 : (run S₁ z f₁₀).eval = PMF.pure none)
    (ht : (run S₂ z f₂₀).eval = PMF.pure (some true)) :
    (run S₁ z f₁).eval none = 1 ∧ Game.advantage (exec S₁ z f₁).eval (exec S₂ z f₂).eval = 1 := by
  have hnone : (run S₁ z f₁).eval = PMF.pure none := by
    ext (_ | b)
    · exact (le_antisymm (PMF.coe_le_one _ _)
        (by simpa [h0] using eval_run_none_antitone S₁ z h1)).trans (by simp)
    · exact (le_antisymm ((eval_run_some_mono S₁ z h1 b).trans (by simp [h0])) zero_le).trans
        (by simp)
  refine ⟨by simp [hnone], ?_⟩
  rw [eval_exec_eq_of_none_eq_zero S₂ z (by simp [ht]) h2, eval_exec, hnone, eval_exec, ht,
    PMF.pure_map, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

section StepHelpers
variable {W X NetQ NetR AdvQ AdvR : Type} {π : Protocol 2 (ZKInput X W) (ZKOutput X) NetQ NetR}
  {A : ExecAdversary 2 (ZKInput X W) (ZKOutput X) NetQ NetR AdvQ AdvR}
  {C : Finset (Fin 2)} {Zenv : Environment 2 (ZKInput X W) (ZKOutput X) AdvQ AdvR} {κ : ℕ}

private theorem eval_run_of_init (z : List Bool) (f : ℕ) {out : Option Bool}
    (h : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP : (π κ C).State,
      (runFrom (ucTypedPushSystem π A C Zenv κ) f (SchedulerState.initial z)
        ⟨none, fun i => PushRole.casesOn i (.idle sA) sP⟩).eval.map (·.1.output) = PMF.pure out) :
    (run (ucTypedPushSystem π A C Zenv κ) z f).eval = PMF.pure out := by
  rw [eval_run]
  refine (PMF.bind_congr_on_support _ _ _ fun st hst => ?_).trans (PMF.bind_const _ _)
  rw [eval_init_ucTypedPushSystem] at hst
  supp_cases hst with ⟨sA, hsA, sP, _, rfl⟩
  exact h sA hsA sP

private theorem eval_runFrom_proto_net (f : ℕ) {tr wl}
    {st : SystemState (ucTypedPushSystem π A C Zenv κ)}
    {rq : RoutedNetQ 2 (ZKInput X W) NetQ} {out : Option Bool}
    (hcont : ∀ (rr : RoutedNetR (ZKOutput X) NetR) (sP' : (π κ C).State) (tr' wl'),
      (runFrom (ucTypedPushSystem π A C Zenv κ) f ⟨.node .adv ⟨.netReply, rr⟩, ∅, tr', wl', none⟩
        (st.updateNode .proto sP')).eval.map (·.1.output) = PMF.pure out) :
    (runFrom (ucTypedPushSystem π A C Zenv κ) (f + 1)
      ⟨.node .proto ⟨.netQuery, rq⟩, ∅, tr, wl, none⟩ st).eval.map (·.1.output) = PMF.pure out := by
  let S := ucTypedPushSystem π A C Zenv κ
  rw [runFrom_succ_node S f rfl rfl (Finset.notMem_empty _)]
  obtain ⟨p, hp⟩ : ∃ p : ProbComp (RoutedNetR (ZKOutput X) NetR × (S.comp .proto).State),
      (S.comp .proto).handle ⟨.netQuery, rq⟩ (st.node .proto) =
        p >>= fun y => pure (.emit .netReply y.1, y.2) := ⟨_, rfl⟩
  rw [hp, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun y _ => ?_).trans (PMF.bind_const _ _)
  rw [pure_bind]
  exact hcont y.1 y.2 _ _
end StepHelpers

section Sharpness
variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)
  [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T] [DecidableEq Z]
  (simComp : ℕ → X → E → ProbComp (T × Z))

/-- **Exact single-step probe fuel sharpness (all `C, κ, z`):** `pushProbeEnv` hits `5` (real;
advantage `1` for `f₂ ≥ 3`, including equal fuels `3, 4`) and `3` (ideal, exact at `{0, 1}`;
advantage `1` for `f₁ ≥ 5`). -/
theorem sigmaZK_typedPush_probe_fuel_sharpness (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let Zenv : Environment 2 (ZKInput X W) (ZKOutput X) (RoutedNetQ 2 _ (SigmaZKFullNetQ X T E Z))
      (RoutedNetR _ (SigmaZKFullNetR X T E Z)) := pushProbeEnv (.inl (0, .query))
    let SR := ucTypedPushSystem (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) C Zenv κ
    let SI := ucTypedPushSystem (fzkMembership cfg.rel).toProtocol (sigmaZKSim cfg simComp) C Zenv κ
    ProbOracleComp.IsQueryBounded (Zenv κ z) 1 ∧
      (run SR z (ucPullBridgeFuel 1 1)).eval none = 0 ∧
      (run SI z (ucPullBridgeFuel 1 0)).eval none = 0 ∧
      (∀ {f₁ f₂}, f₁ < ucPullBridgeFuel 1 1 → ucPullBridgeFuel 1 0 ≤ f₂ →
        (run SR z f₁).eval none = 1 ∧ Game.advantage (exec SR z f₁).eval (exec SI z f₂).eval = 1) ∧
      (∀ {f₁ f₂}, ucPullBridgeFuel 1 1 ≤ f₁ → f₂ < ucPullBridgeFuel 1 0 →
        (run SI z f₂).eval none = 1 ∧
          Game.advantage (exec SR z f₁).eval (exec SI z f₂).eval = 1) := by
  intro _ SR SI
  have hI (b : Bool) : (run SI z (2 + b.toNat)).eval = PMF.pure (cond b (some true) none) :=
    eval_run_of_init z _ fun sA _ _ => by
      let e' : SI.env.State := some ⟨.inr (.inl (0, .query)), fun _ => pure true⟩
      rw [show 2 + b.toNat = b.toNat + 1 + 1 by omega,
        runFrom_succ_env_of_pure SI _ (d := .start z) rfl rfl
          (out := .emit .advQuery (.inl (0, .query))) (e' := e') rfl,
        runFrom_succ_node_of_pure SI _ (i := .adv) rfl rfl (Finset.notMem_empty _)
          (out := .emit .advReply (.inl none)) (s' := (.idle sA : (SI.comp .adv).State)) rfl]
      cases b
      · simp [runFrom_zero, SchedulerState.initial]
      · rw [show true.toNat = 0 + 1 from rfl, runFrom_succ_env_of_pure SI 0 rfl rfl
          (out := .decide true) (e' := (none : SI.env.State)) rfl, runFrom_zero]
        simp
  have hR5 : (run SR z (ucPullBridgeFuel 1 1)).eval = PMF.pure (some true) :=
    eval_run_typedPush_pushProbeEnv_five _ C _ κ z le_rfl
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _), by simp [hR5],
    by simpa [ucPullBridgeFuel] using congrArg (· none) (hI true),
    fun h1 h2 => timeout_and_advantage_one z (Nat.le_of_lt_succ h1) h2
      (eval_run_typedPush_pushProbeEnv_four _ C _ κ z) (hI true),
    fun h1 h2 => ?_⟩
  obtain ⟨hn, ha⟩ := timeout_and_advantage_one z (Nat.le_of_lt_succ h2) h1 (hI false) hR5
  exact ⟨hn, (Game.advantage_comm _ _).trans ha⟩

/-- **Exact ideal-side corrupted-prover sharpness (`ucPullBridgeFuel 1 2 = 7`):** at `C = {0}`,
`sigmaZKCorruptProveAdv x t resp` (`tA = 4`, `sigmaZKCompSimExtQueries {0} 4 = 2`) times out below
`7`, completes at `7`, and gives advantage `1` for every `fuel₁ ≥ ucPullBridgeFuel 1 4 = 11`. -/
theorem sigmaZK_typedPush_ideal_corruptProver_fuel_sharpness (κ : ℕ) (z : List Bool)
    (x : X) (t : T) (resp : E → Z)
    (hacc : ∀ e ∈ (cfg.sampleChallenge κ).eval.support, (cfg.proto κ).Accepts x t e (resp e))
    {fuel₁ fuel₂ : ℕ} (hfuel₁ : ucPullBridgeFuel 1 4 ≤ fuel₁)
    (hfuel₂ : fuel₂ < ucPullBridgeFuel 1 (sigmaZKCompSimExtQueries {0} 4)) :
    let A := sigmaZKCorruptProveAdv (W := W) x t resp
    let Zenv : Environment 2 (ZKInput X W) (ZKOutput X) Unit Unit := pushProbeEnv ()
    let SR := ucTypedPushSystem (sigmaZKProtocol cfg) A {0} Zenv κ
    let SI := ucTypedPushSystem (fzkMembership cfg.rel).toProtocol
      (compSim (sigmaZKSim cfg simComp) A) {0} Zenv κ
    ProbOracleComp.IsQueryBounded (Zenv κ z) 1 ∧ (A κ {0}).IsExtQueryBounded 4 ∧
      (run SI z fuel₂).eval none = 1 ∧
      (run SI z (ucPullBridgeFuel 1 (sigmaZKCompSimExtQueries {0} 4))).eval none = 0 ∧
      Game.advantage (exec SR z fuel₁).eval (exec SI z fuel₂).eval = 1 := by
  intro A Zenv SR SI
  have hAb : (A κ {0}).IsExtQueryBounded 4 := fun _ _ => by
    dsimp only [A, sigmaZKCorruptProveAdv, StateT.run]
    repeat' first | exact .pure _ _ | split
                  | refine ProbOracleComp.isCostBounded_query_bind fun _ => ?_
  have hZb : ProbOracleComp.IsQueryBounded (Zenv κ z) 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  have h6 : (run SI z 6).eval = PMF.pure none := eval_run_of_init z 6 fun sA hsA _ => by
    rcases sA with ⟨⟨⟩, sS⟩
    simp only [compSim, Machine.comp, A, sigmaZKCorruptProveAdv, sigmaZKSim, pure_bind,
      ProbComp.eval_pure] at hsA
    obtain rfl : sS = {} := (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsA)).2
    let e' : SI.env.State := some ⟨.inr (), fun _ => pure true⟩
    rw [runFrom_succ_env_of_pure SI 5 (d := .start z) rfl rfl (out := .emit .advQuery ())
        (e' := e') rfl,
      runFrom_succ_node SI 4 (i := .adv) (input := ⟨.advQuery, ()⟩) rfl rfl (Finset.notMem_empty _)]
    let mkS (e : E) (o : Option X) : (compSim (sigmaZKSim cfg simComp) A κ {0}).State :=
      (PUnit.unit, { fcom := .opened e false, verifier := .done o })
    let g (e : E) : ProbComp (PushOutcome _ × (SI.comp .adv).State) :=
      ucAdvAction (AdvQ := Unit) <$> UC.advance
        (if (cfg.proto κ).verify x t e (resp e) = true then
          ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr (.corruptProve x)) >>=
            fun _ => ProbOracleComp.query (spec := FzkMembershipNetSpec X W) (.inr .deliver) >>=
            fun _ => pure ((), mkS e (some x))
        else pure ((), mkS e none))
    have hstep : (SI.comp .adv).handle ⟨.advQuery, ()⟩ (.idle (PUnit.unit, {})) =
        cfg.sampleChallenge κ >>= g := by
      simp only [g, mkS, SI, ucTypedPushSystem, execSystem, ucAdvComp, compSim, Machine.comp, A,
        sigmaZKCorruptProveAdv, sigmaZKSim, StateT.run, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.runFrom_pure, Finset.mem_singleton, one_ne_zero, ↓reduceIte, bind_assoc, pure_bind,
        map_bind, map_pure, ValComState.stepInput, ValComState.applyOpen, ValComState.stepRouted,
        ValComState.stepBackdoor, ValComState.backdoorView, ValComState.committed,
        ValComState.opened, sigmaZK_advance_sample_bind]
      refine bind_congr fun e => ?_
      split_ifs <;> rfl
    change ((SI.comp .adv).handle ⟨.advQuery, ()⟩ (.idle (PUnit.unit, {})) >>= _).eval.map _ = _
    rw [hstep, ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_bind, PMF.map_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun e he => ?_).trans (PMF.bind_const _ _)
    let sw1 : (SI.comp .adv).State := .waiting fun _ =>
      ProbOracleComp.query (.inr .deliver) >>= fun _ => pure ((), mkS e (some x))
    have hge : g e = pure (.emit .netQuery (.inr (.corruptProve x)), sw1) := by
      simp only [g, show (cfg.proto κ).verify x t e (resp e) = true from hacc e he, ↓reduceIte]
      rfl
    rw [hge, ProbComp.eval_pure, PMF.pure_bind]
    refine eval_runFrom_proto_net 3 fun _ _ _ _ => ?_
    rw [runFrom_succ_node_of_pure SI 2 (i := .adv) rfl rfl (Finset.notMem_empty _)
      (out := .emit .netQuery (.inr .deliver))
      (s' := (.waiting fun _ => pure ((), mkS e (some x)) : (SI.comp .adv).State)) rfl]
    refine eval_runFrom_proto_net 1 fun _ _ _ _ => ?_
    rw [runFrom_succ_node_of_pure SI 0 (i := .adv) rfl rfl (Finset.notMem_empty _)
      (out := .emit .advReply ()) (s' := (.idle (mkS e (some x)) : (SI.comp .adv).State)) rfl,
      runFrom_zero]
    simp
  obtain ⟨hn, hadv⟩ := timeout_and_advantage_one (f₁ := fuel₂) (f₂ := fuel₁) z
    (by simpa [ucPullBridgeFuel, sigmaZKCompSimExtQueries] using Nat.le_of_lt_succ hfuel₂)
    hfuel₁ h6 ((eval_run_ucTypedPushSystem (sigmaZKProtocol cfg) A {0} Zenv κ z hZb hAb
      le_rfl).trans (by rw [eval_exec_pushProbeEnv, PMF.pure_map]))
  exact ⟨hZb, hAb, hn, eval_run_ucTypedPushSystem_none_eq_zero _ _ {0} Zenv κ z hZb
    (compSim_sigmaZKSim_isExtQueryBounded cfg simComp hAb) le_rfl,
    (Game.advantage_comm _ _).trans hadv⟩
end Sharpness

/-! ### 5. Closed inline non-vacuity and sharpness witnesses -/

section Examples
private def exLangDec (x : List Bool) : Bool := if x.take 1 = [true] then true else false
private def exRel (w : Bool) (x : List Bool) : Prop := w = true ∧ x.take 1 = [true]
private instance : DecidableRel exRel := fun _ _ => instDecidableAnd
private noncomputable def exSigma : SigmaProtocol Bool (List Bool) Bool Bool Bool :=
  { State := Unit, commit := fun _ _ => PMF.pure (false, ()), respond := fun _ _ _ _ => true,
    verify := fun x t c z => if exLangDec x then (!t && z) else (t == c) }
private def exCommit (_ : Bool) (_ : List Bool) : ProbComp (Bool × Unit) := pure (false, ())
private def exSim (x : List Bool) (c : Bool) : ProbComp (Bool × Bool) :=
  pure (if exLangDec x then false else c, true)
private noncomputable abbrev exCfg := listRepetitionParams exRel exSigma exCommit
private abbrev exRepSim := listRepetitionSim false exSim
private abbrev exQ := RoutedNetQ 2 (ZKInput (List Bool) Bool)
  (SigmaZKFullNetQ (List Bool) (List Bool) (List Bool) (List Bool))
private abbrev exR := RoutedNetR (ZKOutput (List Bool))
  (SigmaZKFullNetR (List Bool) (List Bool) (List Bool) (List Bool))
private abbrev exDL := Decoder.list Decoder.bool
private abbrev exRP := sigmaZKRealNetPort Decoder.bits Decoder.bool exDL exDL exDL
private abbrev exAuxEnv : Environment 2 (ZKInput (List Bool) Bool) (ZKOutput (List Bool)) exQ exR :=
  fun _ z => (fun _ => exLangDec z) <$> ProbOracleComp.query (.inr (.inl (0, .query)))

private theorem exCfg_sec :
    SigmaZKSecurity exCfg exRepSim (fun _ => 0) (fun κ => ((2 : ℝ≥0)⁻¹) ^ (κ + 1)) :=
  sigmaZKSecurity_listRepetition exSigma false exCommit exSim (fun _ _ => ProbComp.eval_pure _)
    (extract := fun _ _ _ _ _ _ => true) (fun x _ _ _ _ _ hne h1 h2 => by
      by_cases hx : x.take 1 = [true]
      · exact ⟨rfl, hx⟩
      · simp only [SigmaProtocol.Accepts, exSigma, exLangDec, hx, ↓reduceIte, Bool.false_eq_true,
          beq_iff_eq] at h1 h2
        exact absurd (h1.symm.trans h2) hne)
    (simulate := fun x c => PMF.pure (if exLangDec x then false else c, true))
    ⟨fun x _ _ htz => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp htz
      by_cases hx : x.take 1 = [true] <;> simp [SigmaProtocol.Accepts, exSigma, exLangDec, hx],
     fun _ x ⟨_, hx⟩ _ => by simp [SigmaProtocol.transcript, exSigma, exLangDec, hx]⟩
    (fun _ _ => ProbComp.eval_pure _)

private theorem exCfg_accepts (κ : ℕ) {es : List Bool} (hlen : es.length = κ + 1) :
    (exCfg.proto κ).Accepts [true] (List.replicate (κ + 1) false) es
      (List.replicate (κ + 1) true) := by
  simp only [SigmaProtocol.Accepts, listRepetition, List.length_replicate, hlen, and_self,
    decide_true, Bool.true_and, List.all_eq_true]
  rintro ⟨t, _, z⟩ hm
  have ht := List.eq_of_mem_replicate (List.of_mem_zip hm).1
  have hz := List.eq_of_mem_replicate (List.of_mem_zip (List.of_mem_zip hm).2).2
  simp [exSigma, exLangDec, ht, hz]

private theorem exCfg_isPPT :
    exCfg.IsPPT exRepSim encBits (encList encBool) (encList encBool) (encList encBool) := by
  have _ := Decoder.bool.computableInPolyTime
  have hd (b : Bool) : Decoder.bool.decode [b] = b := Decoder.bool.decode_enc b
  exact listRepetitionParams_isPPT exSigma false exCommit exSim
    ⟨fun (_, x, t, c, z) => if x.take 1 = [true] then
        (!Decoder.bool.decode t && Decoder.bool.decode z)
      else (Decoder.bool.decode t == Decoder.bool.decode c), by realize_ppt,
      fun _ x t c z => by simp [exSigma, exLangDec, hd]⟩
    (by realize_ppt)
    (SigmaProtocol.Simulator.IsPPT.of_word
      (program := fun (_, x, c) =>
        pure (encBool (if x.take 1 = [true] then false else Decoder.bool.decode c), encBool true))
      (by realize_ppt [SigmaProtocol.encSimulatorWordInput])
      fun _ x c => by by_cases hx : x.take 1 = [true] <;>
        simp [exSim, exLangDec, hd, hx, PMF.pure_map])

private theorem exAuxEnv_tests (C : Finset (Fin 2)) :
    (sigmaZKExecCutSource Decoder.bits Decoder.bool exDL exDL exDL exRP).Tests
      (zkPartyPort Decoder.bits Decoder.bool) exRP (dummyAdversary 2 exQ exR) C exAuxEnv := by
  let q : exQ := .inl (0, .query)
  refine ⟨((IsOraclePPTOn.query_take (Operation := (WordInterface.exec
      (zkPartyPort Decoder.bits Decoder.bool) exRP).Channel) (.inr ()) (.const (exRP.query q))
    (by fun_prop : ComputableInPolyTime (fun e : EnvParam => e.replyBound) _ _)).bind_with
    (second := fun e _ => pure (exLangDec e.aux))
    (ComputableInPolyTime.isOraclePPTOn (by realize_ppt [exLangDec]))).congr fun _ _ _ _ =>
      congrArg (fun prog => ProbOracleComp.runWith _ prog _) (by
        simp only [exAuxEnv, map_eq_bind_pure_comp, ProbOracleComp.lowerWith,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
          WordInterface.lowerQuery, bind_assoc, pure_bind, Function.comp_def, WordInterface.exec,
          WordInterface.sum, WordInterface.net]
        rfl),
    fun _ => (exRP.query q).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩

-- Closed exact simulator budgets, `κ`-independent concrete bound, and completeness (all `κ, z`).
private example :
    let D := dummyAdversary 2 exQ exR
    (∀ κ, ¬ (sigmaZKSim exCfg exRepSim κ ∅).IsExtQueryBounded 0 ∧
      ¬ (sigmaZKSim exCfg exRepSim κ {0}).IsExtQueryBounded 1) ∧
    Game.IndistinguishableWithin (ucTypedPushGame (sigmaZKProtocol exCfg) D fun _ _ => 5)
      (ucTypedPushGame (fzkMembership exRel).toProtocol
        (compSim (sigmaZKSim exCfg exRepSim) D) fun _ _ => 7)
      (fun κ (_ : Unit) t => ProbOracleComp.IsQueryBounded (t.env κ t.aux) 1)
      (fun κ _ => ((2 : ℝ≥0)⁻¹) ^ (κ + 1)) ∧
    (∀ κ z, (run (ucTypedPushSystem (sigmaZKProtocol exCfg) D ∅
      (sigmaZKHonestEnv [true] true) κ) z 37).eval = PMF.pure (some true)) := by
  refine ⟨fun κ => ⟨fun h => absurd ((sigmaZKSim_isExtQueryBounded_iff exCfg exRepSim κ ∅ 0
      (by simp)).mp h) (by decide), fun h => absurd ((sigmaZKSim_isExtQueryBounded_iff exCfg
      exRepSim κ {0} 1 fun _ => ⟨_, _, List.replicate (κ + 1) false, _,
        exCfg_accepts κ List.length_replicate⟩).mp h) (by decide)⟩,
    ?_, fun κ z => eval_run_sigmaZKHonestEnv_typedPush exCfg κ ⟨rfl, rfl⟩
      (exCfg_sec.commit_realized κ) (fun es hes tz htz => ?_) z (by decide)⟩
  · simpa using sigmaZK_typedPush_indistinguishableWithin exCfg (dummyAdversary 2 exQ exR) exCfg_sec
      (bZ := fun _ _ => 1) (tA := fun _ => 1) (fuel₁ := fun _ _ => 5) (fuel₂ := fun _ _ => 7)
      (fun _ _ _ h => h) (fun _ _ _ _ => by decide) (fun _ _ _ _ => by
        simp only [ucPullBridgeFuel, sigmaZKCompSimExtQueries]
        split_ifs <;> omega) (fun _ _ _ _ => Machine.isExtQueryBounded_id _)
  · have hlen := ((ProbComp.mem_support_replicate_iff (κ + 1) _ es).mp hes).1
    simp only [SigmaProtocol.transcript, listRepetition, exSigma, PMF.mem_support_map_iff,
      PMF.mem_support_iid_iff, PMF.mem_support_pure_iff] at htz
    rcases htz with ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain rfl : v = fun _ => (false, ()) := funext hv
    have hz : List.zipWith (fun (_ : Unit) (_ : Bool) => true) (List.replicate (κ + 1) ()) es =
        List.replicate (κ + 1) true := List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp
    simpa only [List.ofFn_const, List.map_replicate, hz] using exCfg_accepts κ hlen

-- Closed `Profile.execCut` lift (all `C`), `z`-reading env, non-constant `BitString.sampleList`.
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 exQ exR
    let S := compSim (sigmaZKSim exCfg exRepSim) D
    let R κ z := exec (ucTypedPushSystem (sigmaZKProtocol exCfg) D C exAuxEnv κ) z 5
    let I κ z := exec (ucTypedPushSystem (fzkMembership exRel).toProtocol S C exAuxEnv κ) z
      (ucPullBridgeFuel 1 (sigmaZKSimExtQueries C))
    (sigmaZKExecCutTarget Decoder.bits Decoder.bool exRP exRel).Eligible exRP S ∧
      Negligible (fun κ => Game.advantage (Computational.sampled R BitString.sampleList κ)
        (Computational.sampled I BitString.sampleList κ)) := by
  have hEx := sigmaZK_typedPush_execCut exCfg exCfg_sec negligible_zero
    (by simpa [one_div] using negligible_one_div_two_pow.shift 1) _
    Decoder.bits Decoder.bool exDL exDL exDL exCfg_isPPT exRP
    (sigmaZKSourceProfile_eligible_dummy Decoder.bits Decoder.bool exDL exDL exDL)
  refine ⟨hEx.1, (hEx.2 C _ (exAuxEnv_tests C)).2
    (fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
    (fun _ => Machine.isExtQueryBounded_id _) (fun _ _ => by decide) (fun _ _ => by
      simp only [sigmaZKCompSimExtQueries, sigmaZKSimExtQueries]
      split_ifs <;> decide) BitString.sampleList isPPTOn_sampleList⟩

-- Closed non-frozen fuel-timeout sharpness (all `κ, z`) and equal-fuel-4 refutation.
private example (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 exQ exR
    let F := (fzkMembership exCfg.rel).toProtocol
    let A := sigmaZKCorruptProveAdv (W := Bool) [true] (List.replicate (κ + 1) false)
      (fun _ : List Bool => List.replicate (κ + 1) true)
    let Zq := pushProbeEnv (.inl (0, .query))
    let Z1 := pushProbeEnv ()
    ¬ Game.IndistinguishableWithin (ucTypedPushGame (sigmaZKProtocol exCfg) D fun _ _ => 4)
        (ucTypedPushGame F (sigmaZKSim exCfg exRepSim) fun _ _ => 4)
        (fun n (_ : Unit) t => ProbOracleComp.IsQueryBounded (t.env n t.aux) 1) (fun _ _ => 1 / 2) ∧
      Game.advantage
        (exec (ucTypedPushSystem (sigmaZKProtocol exCfg) D {0, 1} Zq κ) z 5).eval
        (exec (ucTypedPushSystem F (sigmaZKSim exCfg exRepSim) {0, 1} Zq κ) z 2).eval
        = 1 ∧
      Game.advantage (exec (ucTypedPushSystem (sigmaZKProtocol exCfg) A {0} Z1 κ) z 11).eval
        (exec (ucTypedPushSystem F (compSim (sigmaZKSim exCfg exRepSim) A) {0} Z1 κ) z 6).eval
        = 1 := by
  obtain ⟨hZb, _, _, hR, _⟩ := sigmaZK_typedPush_probe_fuel_sharpness exCfg exRepSim ∅ κ z
  obtain ⟨_, _, _, _, hI⟩ := sigmaZK_typedPush_probe_fuel_sharpness exCfg exRepSim {0, 1} κ z
  obtain ⟨_, _, _, _, hc⟩ := sigmaZK_typedPush_ideal_corruptProver_fuel_sharpness exCfg exRepSim κ z
    [true] (List.replicate (κ + 1) false) (fun _ => List.replicate (κ + 1) true)
    (fun es hes => exCfg_accepts κ ((ProbComp.mem_support_replicate_iff (κ + 1) _ es).mp hes).1)
    (fuel₁ := 11) (fuel₂ := 6) (by decide) (by decide)
  refine ⟨fun hInd => (by norm_num : ¬ (1 : ℝ≥0) ≤ 1 / 2)
      ((hR (f₁ := 4) (f₂ := 4) (by decide) (by decide)).2.symm.le.trans
        (hInd κ () ⟨∅, pushProbeEnv (.inl (0, .query)), z⟩ hZb)),
    (hI (f₁ := 5) (f₂ := 2) (by decide) (by decide)).2, hc⟩
end Examples

end Cslib.Crypto.Protocols.UC.TypedPush

end
