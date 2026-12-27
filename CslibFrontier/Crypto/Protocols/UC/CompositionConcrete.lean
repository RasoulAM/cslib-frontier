/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.ZeroCoin

/-!
# Concrete single-session UC composition and the sharpness of its error bound

Original library infrastructure (no cited result) in the statistical, call-bounded,
static-corruption, fixed-`n`-party, single-session, pull-only UC port model (#6043, #11047). It is
not Canetti's composition theorem for PPT machines and dynamic sessions.

## The composition theorem

Let `ρ` be a hybrid protocol calling a subroutine, and suppose the subroutine `π` is
indistinguishable from `φ` against the dummy adversary, with simulator `S_D` and error `ε κ qZ`
for environments making at most `qZ` calls. `compose_indistinguishableWithin` states that for
every adversary `A`, the composed protocol `UC.compose ρ π` is indistinguishable from
`UC.compose ρ φ` with simulator `compSim (hybridSim S_D) A`. The environment's test is absorbed
twice, first through `A` and then through `ρ`, so the error is `ε` at the budget
`ucAbsorbBound (ucAbsorbBound qZ qA) qρ`, where `qA` and `qρ` are the call budgets of `A` and `ρ`.
The simulator has call budget `ucCompSimBound (qD + 1) qA`, where `qD` is the budget of `S_D`.

Call budgets (`ucWithinCalls`, `Machine.IsBounded`) charge `1` for each external oracle query and
each private random sample; they do not bound local computation. The versions of this theorem for
an arbitrary admission predicate, which carry no simulator budget, are the `_of_transfer` lemmas
of `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`.

## Sharpness

Both witnesses use the hybrid `orRepeatHybrid k`, which calls its subroutine `k` times and returns
the disjunction of the answers, and the one-call environment `askOnceEnv`.

* *The error grows with the number of subroutine calls.* `bernStepProto L` answers `true` with
  probability `1 / 2 ^ L` on each call and has error `qZ / 2 ^ L` against `falseStepProto`.
  Composed with `orRepeatHybrid k`, one outer call has advantage exactly
  `1 - (1 - 1 / 2 ^ L) ^ k` against every simulator (`advantage_compose_bernStep_eq`), so no
  factor `c < k` can replace `k` in the composed error (`not_compose_factor_lt`).
* *The absorbed budget grows with the hybrid's call budget.* `thresholdProto k` has error `0`
  against `falseCountProto` below `k` calls. Composed with `orRepeatHybrid k`, one outer call has
  advantage exactly `1` against every simulator (`advantage_compose_threshold_eq_one`), so for one
  outer call the absorbed budget must be at least `k` (`not_compose_threshold_of_budget_lt`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.askOnceEnv`: the environment that calls party `0` once and outputs
  its Boolean answer, shared by the sharpness witnesses of the concrete composition theorems.
* `Cslib.Crypto.Protocols.UC.orRepeatHybrid`: the hybrid that calls its subroutine `k` times and
  returns the disjunction of the answers.
* `Cslib.Crypto.Protocols.UC.bernStepProto`, `Cslib.Crypto.Protocols.UC.falseStepProto`: a
  subroutine answering `true` with probability `1 / 2 ^ L` on each call, and its `false` reference.
* `Cslib.Crypto.Protocols.UC.thresholdProto`, `Cslib.Crypto.Protocols.UC.falseCountProto`: a
  subroutine answering `true` from its `k`-th call on, and its `false` reference.

## Main results

* `Cslib.Crypto.Protocols.UC.compose_indistinguishableWithin`: concrete single-session composition
  against every adversary under `ucWithinCalls`, with the simulator's call budget.
* `Cslib.Crypto.Protocols.UC.eval_exec_askOnceEnv_eq_dummy`: against `askOnceEnv` with no
  corruption, every adversary gives the same output distribution as the dummy adversary.
* `Cslib.Crypto.Protocols.UC.bernStepProto_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.advantage_compose_bernStep_eq`,
  `Cslib.Crypto.Protocols.UC.not_compose_factor_lt`: the factor `k` in the composed error is
  sharp.
* `Cslib.Crypto.Protocols.UC.thresholdProto_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.advantage_compose_threshold_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_compose_threshold_of_budget_lt`: for one outer call, the absorbed
  budget is at least the hybrid's call budget.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}

/-! ### Composition against every adversary -/

/-- **Concrete single-session UC composition against every adversary** (`UC.compose`). Suppose
the subroutine `π` is indistinguishable from `φ` against the dummy adversary, with a simulator
`S_D` of call budget `qD κ` and error `ε` under `ucWithinCalls`. Then for every hybrid protocol
`ρ` of call budget `qρ κ` and every adversary `A` of call budget `qA κ`, the simulator
`compSim (hybridSim S_D) A` has call budget `ucCompSimBound (qD κ + 1) (qA κ)`, and
`UC.compose ρ π` against `A` is indistinguishable from `UC.compose ρ φ` against that simulator
with error `ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`: the test is absorbed first
through `A` and then through `ρ`. -/
theorem compose_indistinguishableWithin
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S_D : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((compSim (hybridSim S_D) A) κ C).IsBounded (ucCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin (ucGame (UC.compose ρ π) A)
        (ucGame (UC.compose ρ φ) (compSim (hybridSim S_D) A))
        ucWithinCalls (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  compSim_indistinguishableWithin (fun κ C => hybridSim_isBounded_at (hSD κ C))
    (compose_dummy_indistinguishableWithin hρ hReal) A hA

/-! ### Sharpness of the composed error bound -/

/-- The environment that calls party `0` of a one-party protocol with Boolean outputs once and
outputs its answer (`false` when the party gives none). It makes no adversary query. -/
@[expose] def askOnceEnv {AdvQ AdvR : Type} : Environment 1 Unit Bool AdvQ AdvR := fun _ _ =>
  (Option.getD · false) <$> ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR)
    (Sum.inl ((0 : Fin 1), ()))

/-- `askOnceEnv` with no corruption is a one-call test. -/
theorem askOnceEnv_withinCalls {AdvQ AdvR : Type} (κ : ℕ) :
    ucWithinCalls κ 1 (⟨∅, askOnceEnv (AdvQ := AdvQ) (AdvR := AdvR), []⟩) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (OracleComp.IsCostBounded.query
      (spec := probOracleSpec (execSpec 1 Unit Bool AdvQ AdvR))
      (Sum.inr (Sum.inl ((0 : Fin 1), ()))))

/-- Against `askOnceEnv` with no corruption, the adversary only contributes its initial state,
which the environment never reads: every adversary `S` gives the same output distribution as the
dummy adversary, whatever the protocol and its network interface. -/
theorem eval_exec_askOnceEnv_eq_dummy {NetQ NetR AdvQ AdvR : Type}
    (π : Protocol 1 Unit Bool NetQ NetR)
    (S : ExecAdversary 1 Unit Bool NetQ NetR AdvQ AdvR) (κ : ℕ) :
    (exec π S ∅ askOnceEnv κ []).eval =
      (exec π (dummyAdversary 1 _ _) ∅ askOnceEnv κ []).eval := by
  rw [exec_eq_exec_dummy π S, exec_dummyAdversary, exec_dummyAdversary]
  have habs :
      absorbAdversary ∅ S askOnceEnv κ [] =
        ProbOracleComp.sample (S κ ∅).init >>= fun _ => askOnceEnv κ [] := by
    dsimp only [absorbAdversary, Machine.link, liftAdversary, askOnceEnv]
    refine congrArg (ProbOracleComp.sample (S κ ∅).init >>= ·) (funext fun sS => ?_)
    change Prod.fst <$> (Machine.liftRight (partySpec 1 Unit Bool) (S κ ∅)).runFrom
        ((Option.getD · false) <$>
          ProbOracleComp.query (spec := execSpec 1 Unit Bool AdvQ AdvR) (Sum.inl ((0 : Fin 1), ())))
        sS = _
    rw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map (Option.getD · false) _root_.id <$>
        (StateT.lift (ProbOracleComp.query
          (spec := execSpec 1 Unit Bool _ _) (Sum.inl ((0 : Fin 1), ())))).run sS) = _
    rw [StateT.run_lift]
    simp only [Functor.map_map, bind_pure_comp, Prod.map_fst]
  rw [habs, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (corruptRouter ∅ (π κ ∅)).init.eval.bind (funext fun s => ?_)
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom, ProbOracleComp.runWith_sample_bind,
    PMF.bind_const]

private def readUnitPartyBit : ProbOracleComp (partySpec 1 Unit Bool) Bool :=
  (Option.getD · false) <$> ProbOracleComp.query (spec := partySpec 1 Unit Bool) (0, ())

private def orRepeatExec (k : ℕ) : Game.AttackExec (Fin k) (partySpec 1 Unit Bool) Bool where
  initEnv := false
  execCmd _ acc := (fun b => acc || b) <$> readUnitPartyBit

/-- Hybrid protocol calling party `0` of its single-session subroutine `k` times and returning
the logical OR of the `k` answers. -/
def orRepeatHybrid (k : ℕ) : HybridProtocol 1 Unit Bool Unit Unit Unit Bool := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | .inl _ => (fun b => (some b, ())) <$>
          ((List.finRange k).foldlM (fun acc _ => (fun b => acc || b) <$> readUnitPartyBit) false)
      | .inr _ => pure ((), ()) }

/-- `orRepeatHybrid k` makes at most `k` subroutine party calls per activation. -/
theorem orRepeatHybrid_isBounded (k κ : ℕ) (C : Finset (Fin 1)) :
    (orRepeatHybrid k κ C).IsBounded k := by
  refine ⟨(OracleComp.IsCostBounded.pure () 0).mono (Nat.zero_le k), fun q _ => ?_⟩
  rcases q with p | u
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    simpa [orRepeatExec, Game.AttackExec.compileFrom] using
      (orRepeatExec k).compileFrom_isCostBounded (cost := fun _ => 1) (fun _ => 1)
        (List.finRange k) (fun _ _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)) false
  · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le k)

private def coinStepProto (coin : ProbComp Bool) : Protocol 1 Unit Bool Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | .inl _ => (fun b => (some b, ())) <$> ProbOracleComp.sample coin
      | .inr _ => pure ((), ()) }

/-- Single-session `1`-party protocol drawing a fresh `1 / 2 ^ L` Bernoulli bit on each honest
party query. -/
noncomputable def bernStepProto (L : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  coinStepProto (ProbComp.sampleZeroCoin L)

/-- Ideal stateless `1`-party reference protocol returning `false` on every party query. -/
@[expose] def falseStepProto : Protocol 1 Unit Bool Unit Unit := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun q _ => match q with
      | .inl _ => (fun b => (some b, ())) <$> ProbOracleComp.sample (pure false)
      | .inr _ => pure ((), ()) }

/-- **Subroutine upper bound (`≤ qZ * (1 / 2 ^ L)`)**: `bernStepProto L` and `falseStepProto` are
`ucWithinCalls`-indistinguishable against the dummy adversary with error `qZ * (1 / 2 ^ L)` (hence
`1 / 2 ^ L` at `qZ = 1`). -/
theorem bernStepProto_dummy_indistinguishableWithin (L : ℕ) :
    Game.IndistinguishableWithin (ucDummyGame (bernStepProto L))
      (ucGame falseStepProto (dummyAdversary 1 _ _)) ucWithinCalls
      (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) := by
  intro κ qZ test hZ
  have hN : ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
    hZ.of_le fun q => by cases q <;> simp
  have hstep : ∀ (C : Finset (Fin 1)) q s, CloseTo
      ((Machine.closeEval (((bernStepProto L κ C).handle q).run s)).map (Prod.map _root_.id id))
      (Machine.closeEval (((falseStepProto κ C).handle q).run s))
      ((((1 : ℝ≥0) / 2 ^ L : ℝ≥0) : ℝ≥0∞)) := fun C q s => by
    rcases q with ⟨i, u⟩ | u
    · change CloseTo
        ((Machine.closeEval
            ((fun b => (some b, ())) <$> ProbOracleComp.sample (ProbComp.sampleZeroCoin L))).map
            id)
        (Machine.closeEval
            ((fun b => (some b, ())) <$> ProbOracleComp.sample (pure false))) _
      rw [PMF.map_id, Machine.closeEval_map, Machine.closeEval_map, Machine.closeEval_sample,
        Machine.closeEval_sample, ProbComp.eval_pure]
      have h := (ProbComp.closeTo_eval_sampleZeroCoin_pure_false L).map (fun b => (some b, ()))
      simpa only [PMF.pure_map, ENNReal.coe_div (pow_ne_zero L two_ne_zero), ENNReal.coe_one,
        ENNReal.coe_pow, ENNReal.coe_ofNat] using h
    · have hSame₁ : ((bernStepProto L κ C).handle (.inr u)).run s = pure ((), s) := rfl
      have hSame₂ : ((falseStepProto κ C).handle (.inr u)).run s = pure ((), s) := rfl
      rw [hSame₁, hSame₂]
      change CloseTo
        ((Machine.closeEval (pure ((), s))).map (Prod.map _root_.id id))
        (Machine.closeEval (pure ((), s))) _
      rw [Machine.closeEval_pure, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  have hrun := Machine.indistinguishableWithin_run
    (M₁ := fun _ => corruptRouter test.corrupted (bernStepProto L κ test.corrupted))
    (M₂ := fun _ => corruptRouter test.corrupted (falseStepProto κ test.corrupted))
    (δ := fun _ => (0 : ℝ≥0)) (ε := fun _ => (1 : ℝ≥0) / 2 ^ L)
    (fun _ => id)
    (fun _ => by
      change CloseTo ((ProbComp.eval (pure ())).map id) (ProbComp.eval (pure ())) _
      rw [ProbComp.eval_pure, PMF.map_id]
      exact (CloseTo.refl _).mono zero_le)
    (fun _ => closeTo_closeEval_corruptRouter_handle test.corrupted
      (bernStepProto L κ test.corrupted) (falseStepProto κ test.corrupted) id
      (hstep test.corrupted))
    κ qZ (fun _ => test.env κ test.aux) hN
  simpa only [ucDummyGame, ucGame, exec_dummyAdversary, zero_add] using hrun

private noncomputable def evalCoinFold (p : PMF Bool) : ∀ {k : ℕ}, List (Fin k) → Bool → PMF Bool
  | _, [], acc => PMF.pure acc
  | _, _ :: js, acc => p.bind fun b => evalCoinFold p js (acc || b)

private theorem evalCoinFold_true (p : PMF Bool) {k : ℕ} (l : List (Fin k)) :
    evalCoinFold p l true = PMF.pure true := by
  induction l with
  | nil => simp [evalCoinFold]
  | cons _ js ih => simp only [evalCoinFold, Bool.true_or, ih, PMF.bind_const]

private theorem evalCoinFold_pure_false {k : ℕ} (l : List (Fin k)) (acc : Bool) :
    evalCoinFold (PMF.pure false) l acc = PMF.pure acc := by
  induction l with
  | nil => simp [evalCoinFold]
  | cons _ js ih => simp only [evalCoinFold, PMF.pure_bind, Bool.or_false, ih]

private theorem evalCoinFold_false_apply_false (p : PMF Bool) {k : ℕ} (l : List (Fin k)) :
    (evalCoinFold p l false) false = (p false) ^ l.length := by
  induction l with
  | nil => simp [evalCoinFold]
  | cons _ js ih =>
    simp only [evalCoinFold, PMF.bind_apply, List.length_cons, pow_succ']
    rw [tsum_fintype, Fintype.sum_bool]
    simp [evalCoinFold_true, PMF.pure_apply, ih]

private theorem eval_exec_compose_orRepeat_eq_runWith
    (π : Protocol 1 Unit Bool Unit Unit) {κ : ℕ} (s₀ : (corruptRouter ∅ (π κ ∅)).State)
    (hinit : (corruptRouter ∅ (π κ ∅)).init.eval = PMF.pure s₀) {k : ℕ}
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    (exec (UC.compose (orRepeatHybrid k) π) S ∅ askOnceEnv κ []).eval =
      (ProbOracleComp.runWith
        (fun q t => Machine.closeEval (((corruptRouter ∅ (π κ ∅)).handle (.inl q)).run t))
        ((List.finRange k).foldlM
          (fun acc _ => (fun b => acc || b) <$> readUnitPartyBit) false) s₀).map Prod.fst := by
  have hlink :
      absorbHybrid ∅ (orRepeatHybrid k) askOnceEnv κ [] =
        liftParty (NetQ := RoutedNetQ 1 Unit Unit) (NetR := RoutedNetR Bool Unit)
          ((List.finRange k).foldlM
            (fun acc _ => (fun b => acc || b) <$> readUnitPartyBit) false) := by
    dsimp only [absorbHybrid, Machine.link, askOnceEnv, routeCorrupt, hybridWrap,
      hybridWrapWith, orRepeatHybrid]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_map, Machine.runFrom_query]
    simp only [Finset.notMem_empty, ↓reduceIte, StateT.run, liftParty_map, Functor.map_map]
    exact id_map _
  rw [eval_exec_askOnceEnv_eq_dummy, exec_compose_dummy, exec_dummyAdversary, hlink,
    Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, closeEval_runFrom_liftParty]

private theorem runWith_coinStep_foldlM {k : ℕ} (p : PMF Bool)
    (oracle : (q : Fin 1 × Unit) → Unit → PMF (partySpec 1 Unit Bool q × Unit))
    (horacle : oracle ((0 : Fin 1), ()) () = PMF.map (fun b => (some b, ())) p)
    (l : List (Fin k)) (acc : Bool) :
    (ProbOracleComp.runWith oracle
        (l.foldlM (fun a _ => (fun b => a || b) <$> readUnitPartyBit) acc) ()).map Prod.fst =
      evalCoinFold p l acc := by
  induction l generalizing acc with
  | nil => simp [evalCoinFold]
  | cons _ js ih =>
    rw [List.foldlM_cons, ProbOracleComp.runWith_bind, readUnitPartyBit,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      horacle, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    rw [evalCoinFold]
    refine congrArg p.bind (funext fun b => ?_)
    exact ih (acc || b)

private theorem eval_exec_compose_orRepeat_coinStep {k : ℕ} (coin : ProbComp Bool) (κ : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    (exec (UC.compose (orRepeatHybrid k) (coinStepProto coin)) S ∅ askOnceEnv κ []).eval =
      evalCoinFold coin.eval (List.finRange k) false := by
  have hinit : (corruptRouter ∅ (coinStepProto coin κ ∅)).init.eval = PMF.pure () :=
    ProbComp.eval_pure _
  rw [eval_exec_compose_orRepeat_eq_runWith (coinStepProto coin) () hinit S]
  refine runWith_coinStep_foldlM coin.eval
    (fun q t => Machine.closeEval
      (((corruptRouter ∅ (coinStepProto coin κ ∅)).handle (.inl q)).run t))
    ?_ (List.finRange k) false
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _)]
  dsimp only [coinStepProto, StateT.run]
  rw [Machine.closeEval_map, Machine.closeEval_sample]

/-- **Exact single-session error amplification (`= 1 - (1 - 1 / 2 ^ L) ^ k`)**: against ANY
(possibly unbounded) simulator `S`, `1`-call `askOnceEnv` distinguishes
`UC.compose (orRepeatHybrid k) (bernStepProto L)` vs
`UC.compose (orRepeatHybrid k) falseStepProto` with exact advantage `1 - (1 - 1 / 2 ^ L) ^ k`. -/
theorem advantage_compose_bernStep_eq (k L : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (UC.compose (orRepeatHybrid k) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ) =
      1 - (1 - (1 : ℝ≥0) / 2 ^ L) ^ k := by
  have hreal :
      ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ =
        evalCoinFold (ProbComp.sampleZeroCoin L).eval (List.finRange k) false :=
    eval_exec_compose_orRepeat_coinStep (ProbComp.sampleZeroCoin L) κ (dummyAdversary 1 _ _)
  have hideal :
      ucGame (UC.compose (orRepeatHybrid k) falseStepProto) S ⟨∅, askOnceEnv, []⟩ κ =
        PMF.pure false := by
    rw [ucGame, show falseStepProto = coinStepProto (pure false) from rfl,
      eval_exec_compose_orRepeat_coinStep (pure false) κ S,
      ProbComp.eval_pure, evalCoinFold_pure_false]
  have hfalse :
      (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)) ⟨∅, askOnceEnv, []⟩ κ)
        false = (((1 - (1 : ℝ≥0) / 2 ^ L) ^ k : ℝ≥0) : ℝ≥0∞) := by
    rw [hreal, evalCoinFold_false_apply_false, List.length_finRange,
      ProbComp.eval_sampleZeroCoin_false, ENNReal.coe_pow]
  rw [hideal, Game.advantage_pure_false,
    eq_tsub_of_add_eq (Game.succProbability_add_failProbability _), Game.failProbability, hfalse,
    ENNReal.toNNReal_coe]

/-- **Sharpness of the `k`-factor multiplicative error**: for every `k : ℕ` and factor `c < k`,
there exists `L : ℕ` where `bernStepProto L` vs `falseStepProto` has dummy-adversary `1`-call
error `1 / 2 ^ L`, yet NO simulator `S` can achieve error at most `c * (1 / 2 ^ L)` at `(0, 1)` for
`UC.compose (orRepeatHybrid k)` via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem not_compose_factor_lt (k : ℕ) {c : ℝ≥0} (hc : c < k) :
    ∃ L : ℕ,
      Game.IndistinguishableWithin (ucDummyGame (bernStepProto L))
        (ucGame falseStepProto (dummyAdversary 1 _ _)) ucWithinCalls
        (fun _ qZ => (qZ : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ L)) ∧
      ∀ S : ExecAdversary 1 Unit Bool
          (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
          (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
          (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)),
        ∀ ε_bad : ℕ → ℕ → ℝ≥0, ε_bad 0 1 ≤ c * ((1 : ℝ≥0) / 2 ^ L) →
          ¬ Game.IndistinguishableWithin
              (ucDummyGame (UC.compose (orRepeatHybrid k) (bernStepProto L)))
              (ucGame (UC.compose (orRepeatHybrid k) falseStepProto) S) ucWithinCalls ε_bad := by
  obtain ⟨L, hL⟩ := NNReal.exists_mul_one_div_two_pow_lt_one_sub_pow hc
  refine ⟨L, bernStepProto_dummy_indistinguishableWithin L, fun S ε_bad hbad =>
    Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls 0) ?_⟩
  rw [advantage_compose_bernStep_eq]
  exact lt_of_le_of_lt hbad hL

private def countStepProto (step : ℕ → Bool × ℕ) : Protocol 1 Unit Bool Unit Unit := fun _ _ =>
  { State := ℕ
    init := pure 0
    handle := fun q c => match q with
      | .inl _ => pure (some (step c).1, (step c).2)
      | .inr _ => pure ((), c) }

/-- Deterministic `1`-party counter protocol returning `false` on its first `k - 1` party
queries and `true` from the `k`-th party query onward (`k ≥ 1`). -/
def thresholdProto (k : ℕ) : Protocol 1 Unit Bool Unit Unit :=
  countStepProto fun c => (decide (k ≤ c + 1), c + 1)

/-- Matching counter reference returning `false` on every party query while advancing state
identically to `thresholdProto`. -/
def falseCountProto : Protocol 1 Unit Bool Unit Unit :=
  countStepProto fun c => (false, c + 1)

/-- **Below-`k`-calls dummy indistinguishability (`0` error for `qZ < k`)**: against any
dummy-adversary environment making fewer than `k` calls (`ucWithinCalls κ qZ` with `qZ < k`),
`thresholdProto k` is identically distributed (`0` error) to `falseCountProto`. -/
theorem thresholdProto_dummy_indistinguishableWithin (k : ℕ) :
    Game.IndistinguishableWithin (ucDummyGame (thresholdProto k))
      (ucGame falseCountProto (dummyAdversary 1 _ _)) ucWithinCalls
      (fun _ qZ => if qZ < k then 0 else 1) := by
  intro κ qZ test hZ
  by_cases hlt : qZ < k
  · simp only [hlt, ↓reduceIte, nonpos_iff_eq_zero, ucDummyGame, ucGame, exec_dummyAdversary]
    dsimp only [corruptRouter, thresholdProto, falseCountProto, countStepProto]
    rw [Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_bind,
      Machine.closeEval_runFrom, Machine.closeEval_runFrom]
    have hq : ProbOracleComp.IsQueryBounded (test.env κ test.aux) qZ :=
      hZ.of_le fun q => by
        rcases q with _ | _
        · exact Nat.zero_le _
        · exact le_rfl
    let o₁ : (q : Fin 1 × Unit ⊕ RoutedNetQ 1 Unit Unit) → ℕ →
        PMF (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) q × ℕ) :=
      fun q s => Machine.closeEval
        (((corruptRouter test.corrupted
          (countStepProto (fun c => (decide (k ≤ c + 1), c + 1)) κ test.corrupted)).handle q).run s)
    let o₂ : (q : Fin 1 × Unit ⊕ RoutedNetQ 1 Unit Unit) → ℕ →
        PMF (execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) q × ℕ) :=
      fun q s => Machine.closeEval
        (((corruptRouter test.corrupted
          (countStepProto (fun c => (false, c + 1)) κ test.corrupted)).handle q).run s)
    have hcomm :=
      (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
        o₁ (fun _ : Unit => o₂) (fun _ : ℕ => PMF.pure ()) id (fun rem c => c + rem < k)
        (fun _ _ h => by omega)
        (fun rem q s hinv => by
          have hstep : o₁ q s = o₂ q s ∧ ∀ r c', (r, c') ∈ (o₂ q s).support → c' ≤ s + 1 := by
            have hlt' : ¬ (k ≤ s + 1) := by omega
            dsimp only [o₁, o₂, corruptRouter, countStepProto]
            rcases q with ⟨i, _⟩ | ⟨⟨i, _⟩ | _⟩
            · by_cases hi : i ∈ test.corrupted
              · simp [hi, StateT.run_pure]
              · simp [StateT.run, hi, hlt']
            · by_cases hi : i ∈ test.corrupted
              · simp only [routeNet, hi, ↓reduceIte, StateT.run_map]
                simp [StateT.run, hlt']
              · simp [routeNet, hi, StateT.run_pure]
            · simp only [routeNet, StateT.run_map]
              simp [StateT.run]
          refine ⟨?_, fun ans s' hm' => ?_⟩
          · simp only [hstep.1, PMF.pure_bind, PMF.map, id, Function.comp_def]
          · rw [hstep.1] at hm'
            have := hstep.2 ans s' hm'
            omega)
        hq (by omega : (0 : ℕ) + qZ < k)).1
    have hrun : ProbOracleComp.runWith o₁ (test.env κ test.aux) 0 =
        ProbOracleComp.runWith o₂ (test.env κ test.aux) 0 := by
      rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
      have hmap := congrArg (PMF.map Prod.snd) hcomm
      simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.mk.eta,
        PMF.bind_pure, id] using hmap
    change Game.advantage ((ProbOracleComp.runWith o₁ (test.env κ test.aux) 0).map Prod.fst)
      ((ProbOracleComp.runWith o₂ (test.env κ test.aux) 0).map Prod.fst) = 0
    rw [hrun]
    exact Game.advantage_self _
  · simp only [hlt, ↓reduceIte]
    exact Game.advantage_le_one _ _

private theorem eval_exec_compose_orRepeat_countStep {k : ℕ} (step : ℕ → Bool × ℕ) (κ : ℕ)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    (exec (UC.compose (orRepeatHybrid k) (countStepProto step)) S ∅ askOnceEnv κ []).eval =
      PMF.pure
        ((List.finRange k).foldl
          (fun (p : Bool × ℕ) _ => (p.1 || (step p.2).1, (step p.2).2)) (false, 0)).1 := by
  rw [eval_exec_compose_orRepeat_eq_runWith (countStepProto step) (0 : ℕ) (ProbComp.eval_pure _) S]
  have hrun := Game.SymbolicSound.runWith_compileFrom_eq_pure
    (M := Game.SymMachine.ofTotal (false, 0) fun (p : Bool × ℕ) (_ : Fin k) =>
      (p.1 || (step p.2).1, (step p.2).2))
    (exec := orRepeatExec k)
    (step := fun q (t : ℕ) => Machine.closeEval
      (((corruptRouter ∅ (countStepProto step κ ∅)).handle (.inl q)).run t))
    (proj := _root_.id)
    (fun _ _ _ _ _ hst hrel _ _ hm => by
      cases hst
      cases hrel
      dsimp only [orRepeatExec, readUnitPartyBit] at hm
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,
        corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _)] at hm
      simpa [countStepProto, StateT.run, Prod.map] using hm)
    (Game.SymMachine.evalFrom_ofTotal _ _ (List.finRange k) (false, 0)) rfl
  exact (congrArg (PMF.map Prod.fst) hrun).trans (PMF.pure_map _ _)

/-- Fold a `Bool × ℕ` accumulator over `l` where every step returns `false` and increments the
counter: the accumulator remains `false`. -/
theorem foldl_falseCount_fst {k : ℕ} (l : List (Fin k)) (c : ℕ) :
    (l.foldl (fun (p : Bool × ℕ) _ => (p.1 || false, p.2 + 1)) (false, c)).1 = false := by
  induction l generalizing c with
  | nil => rfl
  | cons _ js ih => simpa only [List.foldl_cons, Bool.false_or] using ih (c + 1)

/-- Fold a threshold-counter step over `l`: the output flag is `acc` or whether `l` is nonempty
and the final counter reaches `k`. -/
theorem foldl_threshold_fst {k : ℕ} (l : List (Fin k)) (acc : Bool) (c : ℕ) :
    (l.foldl (fun (p : Bool × ℕ) _ => (p.1 || decide (k ≤ p.2 + 1), p.2 + 1)) (acc, c)).1 =
      (acc || (!l.isEmpty && decide (k ≤ c + l.length))) := by
  induction l generalizing acc c with
  | nil => simp
  | cons _ js ih =>
    rw [List.foldl_cons, ih]
    rcases js with _ | ⟨y, ys⟩
    · simp
    · cases h1 : decide (k ≤ c + 1)
      · simp [show c + 1 + (ys.length + 1) = c + (ys.length + 1 + 1) from by omega]
      · simp only [decide_eq_true_eq] at h1
        have h2 : decide (k ≤ c + (ys.length + 1 + 1)) = true :=
          decide_eq_true (by omega)
        simp [List.isEmpty_cons, List.length_cons, h2]

/-- **Exact absorbed-budget break (`= 1`)**: for `1 ≤ k`, against ANY (possibly unbounded)
simulator `S`, `1`-call `askOnceEnv` distinguishes
`UC.compose (orRepeatHybrid k) (thresholdProto k)` from
`UC.compose (orRepeatHybrid k) falseCountProto` with exact advantage `= 1`. -/
theorem advantage_compose_threshold_eq_one {k : ℕ} (hk : 1 ≤ k)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)))
    (κ : ℕ) :
    Game.advantage
        (ucDummyGame (UC.compose (orRepeatHybrid k) (thresholdProto k)) ⟨∅, askOnceEnv, []⟩ κ)
        (ucGame (UC.compose (orRepeatHybrid k) falseCountProto) S ⟨∅, askOnceEnv, []⟩ κ) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm
    (fun b hb => ?_) (fun b hb => ?_)
  · rw [ucDummyGame, ucGame, thresholdProto, eval_exec_compose_orRepeat_countStep,
      foldl_threshold_fst, List.length_finRange,
      List.isEmpty_eq_false_iff.mpr (by simp [List.finRange, Nat.ne_of_gt hk])] at hb
    simpa using hb
  · simpa only [ucGame, falseCountProto, eval_exec_compose_orRepeat_countStep,
      foldl_falseCount_fst, PMF.mem_support_pure_iff] using hb

/-- **The absorbed budget must grow linearly with the hybrid's call budget.** By
`thresholdProto_dummy_indistinguishableWithin`, `thresholdProto k` has error `0` against
`falseCountProto` below `k` calls, and `orRepeatHybrid k` makes `k` subroutine calls per
activation. A composed bound that charged this subroutine error at an absorbed budget `qSub qZ k`
with `qSub 1 k < k` would claim error `0` for one outer call, and no simulator achieves that. So
for one outer call the absorbed budget is at least the hybrid's call budget `k`;
`ucAbsorbBound 1 k = 2 * k + 3` meets this up to a constant factor.

The hypothesis `qSub 1 k < k` forces `1 ≤ k`. The statement concerns one outer call only, so it
does not separate the mixed term `qZ * qρ` of `ucAbsorbBound` from its linear terms: without the
mixed term the budget at `qZ = 1` is still `k + 3`. -/
theorem not_compose_threshold_of_budget_lt {k : ℕ} {qSub : ℕ → ℕ → ℕ} (hlt : qSub 1 k < k)
    (S : ExecAdversary 1 Unit Bool
      (Unit ⊕ RoutedNetQ 1 Unit Unit) (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (UC.compose (orRepeatHybrid k) (thresholdProto k)))
        (ucGame (UC.compose (orRepeatHybrid k) falseCountProto) S)
        ucWithinCalls (fun _ qZ => if qSub qZ k < k then 0 else 1) :=
  Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askOnceEnv, []⟩ (askOnceEnv_withinCalls 0) (by
    rw [advantage_compose_threshold_eq_one (Nat.one_le_of_lt hlt)]
    simp [hlt])

end Cslib.Crypto.Protocols.UC
