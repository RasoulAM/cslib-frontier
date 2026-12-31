/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Fuel-Timeout Threshold Helpers for `ucTypedPushSystem`

Original library infrastructure (no cited external theorem): protocol- and `n`-generic asymmetric
fuel-timeout threshold lemmas for `ucTypedPushSystem`, shared across `RandSFE.TypedPushOfBitOT` and
`RandSFE.TypedPushPolyTimeTwoParty.Thresholds`.

## Model and scope

Holds for every `n : ℕ` (including `n = 0`), arbitrary message types, and static corruption `Cset`
(no hardness assumptions; separations reflect scheduler fuel exhaustion, not protocol attacks).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_univ_probe_threshold`: full-corruption
  threshold on `repeatPushProbeEnv q bZ` (`2 * bZ + 1` ideal vs. `4 * bZ + 1` real).
* `Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_twoQuery_probe_threshold`: two-query
  threshold on `pushProbeEnv q` (`6` vs. `7` ideal against `5` real).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability

private theorem runFrom_univ_probe_loop {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    (φ : Protocol n In Out BackQ BackR)
    (S : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR))
    (κ : ℕ) (hS0 : (S κ Finset.univ).IsExtQueryBounded 0)
    (q : RoutedNetQ n In NQ) (z : List Bool) (k : ℕ) :
    let ideal := ucTypedPushSystem φ S Finset.univ Z κ
    ∀ (ts : SchedulerState _ _) (st : SystemState ideal) d sA, ts.output = none → ts.halted = ∅ →
      ts.token = .env d → ideal.env.handle d st.env = ucEnvAction <$>
        UC.advance (repeatPushProbeEnv q k κ z) → st.node .adv = .idle sA →
      (runFrom ideal (2 * k) ts st).eval.map (fun x => x.1.output) = PMF.pure none := by
  induction k with
  | zero => exact fun _ _ _ _ ho _ _ _ _ => by simp [runFrom_zero, ho]
  | succ k ih =>
    intro ideal ts st d sA ho hh ht hE hA
    let e' : ideal.env.State := some ⟨.inr q, fun _ => repeatPushProbeEnv q k κ z⟩
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      runFrom_succ_env_of_pure ideal _ (out := .emit .advQuery q) (e' := e') ho ht hE,
      runFrom_succ_node ideal (2 * k) (i := .adv) (by simpa [SchedulerState.stepEnv] using ho) rfl
        (by simp [SchedulerState.stepEnv, hh]), ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y hy => ?_
    have hstep (p : ProbOracleComp (UC.netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
        (RoutedNetR Out NR × (S κ Finset.univ).State)) (hp : ProbOracleComp.IsQueryBounded p 0) :
        ∀ y ∈ (ucAdvAction (In := In) (Out := Out) (NetQ := BackQ) (NetR := BackR)
          (AdvQ := RoutedNetQ n In NQ) (AdvR := RoutedNetR Out NR) <$> UC.advance p).eval.support,
          ∃ r sA', y = (.emit .advReply r, .idle sA') := by
      induction p using OracleComp.induction with
      | pure res => exact fun y hy' => ⟨res.1, res.2, by
          simpa [UC.advance_pure, ucAdvAction, map_pure, ProbComp.eval_pure] using hy'⟩
      | query_bind u _ ihp =>
        refine fun y hy' => match u with
        | .inl _ => by
          rw [UC.advance_sample, map_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy'
          obtain ⟨a, _, ha⟩ := hy'
          exact ihp a ((OracleComp.IsCostBounded.liftBind_iff.mp hp).2 a) y ha
        | .inr _ => absurd (OracleComp.IsCostBounded.liftBind_iff.mp hp).1 (by simp)
    obtain ⟨r, sA', rfl⟩ := hstep _ (hS0 q sA) y (by rwa [hA] at hy)
    exact ih _ _ (.deliver ⟨.advReply, r⟩) sA' ho hh rfl rfl (SystemState.updateNode_node_self ..)

/-- Full-corruption asymmetric fuel threshold on `repeatPushProbeEnv q bZ`: for any `n` (including
`0`) and any simulator `S` making `0` external queries at `Finset.univ`, the ideal run times out
for `fuel < ucPullBridgeFuel bZ 0 = 2 * bZ + 1` and completes from `2 * bZ + 1` on, while the real
dummy-adversary run completes from `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`. -/
theorem eval_run_ucTypedPushSystem_univ_probe_threshold {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    (π : Protocol n In Out NQ NR) (φ : Protocol n In Out BackQ BackR)
    (S : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    {κ : ℕ} (hS0 : (S κ Finset.univ).IsExtQueryBounded 0)
    (q : RoutedNetQ n In NQ) (bZ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem π (dummyAdversary n _ _) Finset.univ (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem φ S Finset.univ (repeatPushProbeEnv q bZ) κ
    (∀ fuel, fuel < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 0 ≤ fuel →
        (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, ucPullBridgeFuel bZ 0 ≤ fuel₂ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₁ < ucPullBridgeFuel bZ 1 then 1 else 0) := by
  intro real ideal
  have hilo (fuel) (hf : fuel < ucPullBridgeFuel bZ 0) :
      (TypedPush.run ideal z fuel).eval = PMF.pure none := by
    refine eval_run_eq_pure_none_of_le ideal z
      (Nat.le_of_lt_succ (by simpa [ucPullBridgeFuel] using hf)) ?_
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, -, sP, -, rfl⟩
    exact runFrom_univ_probe_loop φ S (repeatPushProbeEnv q bZ) κ hS0 q z bZ
      (SchedulerState.initial z) _ (.start z) sA rfl rfl rfl rfl rfl
  have hihi (fuel) (hf : ucPullBridgeFuel bZ 0 ≤ fuel) :
      (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have hE : (UC.exec φ S Finset.univ (repeatPushProbeEnv q bZ) κ z).eval = PMF.pure true := by
      rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ => ?_
      clear * -
      induction bZ generalizing s with
      | zero => rw [repeatPushProbeEnv, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      | succ k ih =>
        rw [repeatPushProbeEnv, queryAdv, Machine.runFrom_bind, Machine.runFrom_query,
          Machine.closeEval_bind, PMF.map_bind]
        exact Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ => ih y.2
    rw [eval_run_ucTypedPushSystem φ S Finset.univ _ κ z
      ((repeatPushProbeEnv_isQueryBounded q bZ κ z).of_le fun u => by cases u <;> simp)
      hS0 hf, hE, PMF.pure_map]
  obtain ⟨hrlo, hrhi⟩ := eval_run_repeatPushProbeEnv_dummy π Finset.univ q κ z bZ
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₂ => ?_⟩
  rw [← typedPushGame, ← typedPushGame]
  split_ifs with hf₁
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrlo fuel₁ hf₁) (hihi fuel₂ hf₂)]
    simp
  · rw [advantage_typedPushGame_of_eval_run_eq_pure (hrhi fuel₁ (by omega)) (hihi fuel₂ hf₂)]
    simp

private theorem run_twoQuery_ideal_steps {n : ℕ} {In Out NQ NR BackQ BackR : Type}
    (φ : Protocol n In Out BackQ BackR)
    (H : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (Cset : Finset (Fin n)) (κ : ℕ) (z : List Bool) (q : RoutedNetQ n In NQ)
    (q₁ q₂ : RoutedNetQ n In BackQ) (rep : RoutedNetR Out NR)
    (hH : ∀ s, ∃ k : RoutedNetR Out BackR → (H κ Cset).State,
      ((H κ Cset).handle q).run s =
        queryNet q₁ >>= fun r => queryNet q₂ >>= fun _ => pure (rep, k r))
    (hφ₁ : ∀ sP, ∃ r₁ sP', (ucProtoComp φ κ Cset).handle ⟨.netQuery, q₁⟩ sP =
      pure (.emit .netReply r₁, sP'))
    (hφ₂ : ∀ sP, ∃ r₂ sP', (ucProtoComp φ κ Cset).handle ⟨.netQuery, q₂⟩ sP =
      pure (.emit .netReply r₂, sP'))
    (rem : ℕ) (v : Option Bool) (hv : (rem = 0 ∧ v = none) ∨ (rem = 1 ∧ v = some true)) :
    (TypedPush.run (ucTypedPushSystem φ H Cset (pushProbeEnv q) κ) z (rem + 6)).eval =
      PMF.pure v := by
  let Sys := ucTypedPushSystem φ H Cset (pushProbeEnv q) κ
  rw [eval_run, eval_init_ucTypedPushSystem]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
  supp_cases hst with ⟨sA, -, sP, -, rfl⟩
  obtain ⟨k, ha⟩ := hH sA
  obtain ⟨r₁, sP₁, hpr1⟩ := hφ₁ sP
  obtain ⟨r₂, sP₂, hpr2⟩ := hφ₂ sP₁
  have hpr1' : (Sys.comp .proto).handle ⟨.netQuery, q₁⟩ sP = pure (.emit .netReply r₁, sP₁) := hpr1
  have hpr2' : (Sys.comp .proto).handle ⟨.netQuery, q₂⟩ sP₁ = pure (.emit .netReply r₂, sP₂) := hpr2
  have hne := Finset.notMem_empty (α := PushRole)
  have hadv1 : (Sys.comp .adv).handle ⟨.advQuery, q⟩ (.idle sA) =
      pure (.emit .netQuery q₁, .waiting _) :=
    (congrArg (fun p => ucAdvAction <$> UC.advance p) ha).trans rfl
  rw [runFrom_succ_env_of_pure Sys (rem + 5) rfl rfl rfl,
    runFrom_succ_node_of_pure Sys (rem + 4) (i := .adv) rfl rfl (hne _) hadv1,
    runFrom_succ_node_of_pure Sys (rem + 3) (i := .proto) rfl rfl (hne _) hpr1',
    runFrom_succ_node_of_pure Sys (rem + 2) (i := .adv) rfl rfl (hne _) rfl,
    runFrom_succ_node_of_pure Sys (rem + 1) (i := .proto) rfl rfl (hne _) hpr2',
    runFrom_succ_node_of_pure Sys rem (i := .adv) rfl rfl (hne _) rfl]
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rw [runFrom_succ_env_of_pure Sys 0 rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl

/-- Two-query asymmetric fuel threshold on `pushProbeEnv q`: when `Sym κ Cset = H κ Cset` handles
`q` via two deterministic ideal-protocol queries `q₁`, `q₂`, the ideal run times out for `fuel ≤ 6`
and completes from `7` on, whereas the real dummy-adversary run completes from `5`. -/
theorem eval_run_ucTypedPushSystem_twoQuery_probe_threshold {n : ℕ}
    {In Out NQ NR BackQ BackR : Type} (π : Protocol n In Out NQ NR)
    (φ : Protocol n In Out BackQ BackR)
    (Sym H : Adversary n (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (RoutedNetQ n In BackQ) (RoutedNetR Out BackR))
    (Cset : Finset (Fin n)) (κ : ℕ) (z : List Bool) (q : RoutedNetQ n In NQ)
    (q₁ q₂ : RoutedNetQ n In BackQ) (rep : RoutedNetR Out NR) (hSym : Sym κ Cset = H κ Cset)
    (hH : ∀ s, ∃ k : RoutedNetR Out BackR → (H κ Cset).State,
      ((H κ Cset).handle q).run s =
        queryNet q₁ >>= fun r => queryNet q₂ >>= fun _ => pure (rep, k r))
    (hφ₁ : ∀ sP, ∃ r₁ sP', (ucProtoComp φ κ Cset).handle ⟨.netQuery, q₁⟩ sP =
      pure (.emit .netReply r₁, sP'))
    (hφ₂ : ∀ sP, ∃ r₂ sP', (ucProtoComp φ κ Cset).handle ⟨.netQuery, q₂⟩ sP =
      pure (.emit .netReply r₂, sP')) :
    let real := ucTypedPushSystem π (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem φ Sym Cset (pushProbeEnv q) κ
    (∀ fuel, fuel ≤ 6 → (TypedPush.run ideal z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel → (TypedPush.run ideal z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (TypedPush.exec real z fuel₁).eval (TypedPush.exec ideal z fuel₂).eval =
          if fuel₂ ≤ 6 then 1 else 0) := by
  intro real ideal
  have hmk {In' Out' NQ' NR' AQ AR} (A : ExecAdversary n In' Out' NQ' NR' AQ AR) :
      ucAdvComp A κ Cset = ucAdvComp (fun _ _ => A κ Cset) κ Cset :=
    congrArg (PushComponent.mk _ _) (funext fun ⟨p, _⟩ => funext fun st => by
      cases p <;> cases st <;> rfl)
  have hideal : ideal = ucTypedPushSystem φ H Cset (pushProbeEnv q) κ :=
    congrArg (fun c => execSystem _ c _) <| (hmk _).trans <|
      (congrArg (fun M => ucAdvComp (fun _ _ => M) κ Cset) hSym).trans (hmk H).symm
  have hilo (fuel) (hf : fuel ≤ 6) : (TypedPush.run ideal z fuel).eval = PMF.pure none :=
    eval_run_eq_pure_none_of_le ideal z hf
      (hideal ▸ run_twoQuery_ideal_steps φ H Cset κ z q q₁ q₂ rep hH hφ₁ hφ₂ 0 none
        (.inl ⟨rfl, rfl⟩))
  have hihi (fuel) (hf : 7 ≤ fuel) : (TypedPush.run ideal z fuel).eval = PMF.pure (some true) := by
    have h7 : (TypedPush.run ideal z 7).eval = PMF.pure (some true) :=
      hideal ▸ run_twoQuery_ideal_steps φ H Cset κ z q q₁ q₂ rep hH hφ₁ hφ₂ 1 (some true)
        (.inr ⟨rfl, rfl⟩)
    exact (eval_run_eq_of_none_eq_zero ideal z (by simp [h7]) hf).trans h7
  refine ⟨hilo, hihi, fun fuel₁ fuel₂ hf₁ => ?_⟩
  have hreal := eval_run_typedPush_pushProbeEnv_five π Cset q κ z hf₁
  split_ifs with hf₂
  · rw [← typedPushGame, ← typedPushGame,
      advantage_typedPushGame_of_eval_run_eq_pure hreal (hilo fuel₂ hf₂)]
    simp
  · rw [← typedPushGame, ← typedPushGame,
      advantage_typedPushGame_of_eval_run_eq_pure hreal (hihi fuel₂ (by omega))]
    simp

end Cslib.Crypto.Protocols.UC
