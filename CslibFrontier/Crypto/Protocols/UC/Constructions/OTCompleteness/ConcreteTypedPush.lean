/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.Concrete
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.WordInterfaceConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Embedded `UC.TypedPush` Concrete Security, Composition, and Separations for Malicious GMW

Lifts the concrete UC security bounds, modular inner/outer single-session and dynamic multi-session
composition transfers, honest-execution completeness, and sharp separations of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/Concrete.lean` (for `fAuthGMW`-
hybrid malicious `n`-party Boolean-circuit GMW `maliciousGMWAuthProtocol`) into `ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, `PullBridgeConcrete.lean`,
`Concrete.lean`). Original library infrastructure (no cited theorem is claimed).

## Model and scope

* **Embedded pull-bridge `UC.TypedPush`, static corruption, unbounded local computation:**
  quantifies strictly over embedded pull wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`) in
  `ucTypedPushSystem`, not native `PushComponent`/`EnvComponent`; honest-party isolation relies on
  the runtime `i ∈ Cset` check in `UC.corruptRouter`; local computation, state sizes, and message
  lengths are unbounded; no equivalence with polynomial-time ITM UC ([Canetti2020]) is claimed.
* **Tighter protocol & simulator budgets:** `maliciousGMWAuthProtocol` draws zero private coins
  (`maliciousGMWAuthProtocol_isBounded_zero`, tightening `gmwHybridBudget + 1` to `0`, giving
  circuit-size-independent reachable-run budget `tA + fuel * max tZ tA`). `maliciousGMWAuthSim`
  draws zero private coins and makes at most `gmwAuthSimExtBound Cset` (`0` for `Finset.univ`,
  `Cset.card + 2` otherwise; `2` on honest `∅`, independent of `n`, and `≤ n + 2`) queries.
* **External-query fuel vs. total calls:** `ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1` counts
  external queries only. Unconditional `0`-error authenticated, outer `UC.compose`, and dynamic
  `composeDyn` dummy lifts need only external-query bounds; inner `fAuthGMW` substitution and
  `ucWithinCalls` dynamic composition keep total-call budgets where the pull transfer needs them
  while tightening fuel via `max 1 (gmwAuthSimExtBound Cset)` for `hybridSim`/`dynHybridSim`.
* **Honest completion, separations, & sharpness:** `maliciousGMWAuthHonestEnv` completes to
  `PMF.pure (some true)` on real (`ucPullBridgeFuel _ 1`) and ideal (`ucPullBridgeFuel _ 2`,
  independent of `n`) runs and separates wrong `fsfe g` (advantage `1`, every simulator `S` with no
  query bound, every ideal `fuel₂`). `gmwAbortEnv` is sharp at `6` vs. `7` steps and separates every
  `0`-external-query `S` (advantage `1`, `fuel₁ ≥ 7`, every `fuel₂`). `repeatPushProbeEnv` is
  all-`bZ` real-side sharp at `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`.

## Main definitions

`gmwAuthSimExtBound`, `gmwHonestEnvQueries`.

## Main results

* **Budgets & completion:** `maliciousGMWAuthProtocol_isBounded_zero`,
  `maliciousGMWAuthSim_isBounded`, `isQueryBounded_run_maliciousGMWAuth_typedPush`,
  `isQueryBounded_run_fsfe_maliciousGMWAuth_typedPush`,
  `eval_run_maliciousGMWAuth_typedPush_none_eq_zero`.
* **Exact `0`-error realization:** `eval_run_maliciousGMWAuth_dummy_typedPush_eq`,
  `eval_run_maliciousGMWAuth_compSim_typedPush_eq`,
  `maliciousGMWAuth_dummy_typedPush_indistinguishableWithin`,
  `maliciousGMWAuth_typedPush_indistinguishableWithin`, `maliciousGMWAuth_typedPush_of_polyBounded`.
* **Modular composition:** `maliciousGMWAuth_compose_auth_dummy_typedPush_indistinguishableWithin`,
  `maliciousGMWAuth_compose_auth_typedPush_indistinguishableWithin`,
  `maliciousGMWAuth_compose_typedPush_indistinguishableWithin`,
  `maliciousGMWAuth_composeDyn_dummy_typedPush_indistinguishableWithin`,
  `maliciousGMWAuth_composeDyn_typedPush_indistinguishableWithin`.
* **Completion, separations, & sharpness:** `eval_run_maliciousGMWAuthHonestEnv_typedPush`,
  `advantage_maliciousGMWAuth_wrongSFE_typedPush_eq_one`,
  `not_indistinguishableWithin_maliciousGMWAuth_wrongSFE_typedPush`,
  `eval_run_gmwAbortEnv_real_typedPush_sharp`, `advantage_gmwAbortEnv_zeroCall_typedPush_eq_one`,
  `not_indistinguishableWithin_maliciousGMWAuth_zeroCall_typedPush`,
  `maliciousGMWAuth_typedPush_fuel_sharpness`.

## References

* [Canetti2020] (§3.1.2, §4, §6.1), [BonehShoup2023] (§23.5.3), [Goldreich2004] (§7.5.2.3).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Circuits Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Per-activation budgets, reachable-run sampling, and zero-timeout completion -/

section Budgets

/-- Coalition-indexed per-activation external-query (and total-call) bound for
`maliciousGMWAuthSim`: `0` when `Cset = Finset.univ`, and `Cset.card + 2` otherwise (`2` on the
all-honest coalition `∅`, independent of `n`, and always `≤ n + 2`). -/
@[expose] def gmwAuthSimExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0 else Cset.card + 2

/-- `maliciousGMWAuthProtocol` is deterministic and draws zero private coins per initialization
and activation (tightening `gmwHybridBudget n wIn wOut C + 1` to `0`). -/
theorem maliciousGMWAuthProtocol_isBounded_zero (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (maliciousGMWAuthProtocol n wIn wOut C κ Cset).IsBounded 0 := by
  have hf : (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).IsBounded
      0 := isBounded_routeCorrupt Cset (fAuthGMW_isBounded n (gmwCap n wIn wOut C) κ Cset)
  refine ⟨?_, fun q ⟨sH, sF⟩ => ?_⟩
  · change OracleComp.IsQueryBounded
      ((maliciousGMWAuthHybrid n wIn wOut C κ Cset).init >>= fun s₁ =>
        (corruptRouter Cset ((fAuthGMW n (gmwCap n wIn wOut C)).toProtocol κ Cset)).init >>=
          fun s₂ => pure (s₁, s₂)) 0
    exact (OracleComp.IsCostBounded.pure _ 0).bind fun _ =>
      hf.1.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.run_interpret (cost := Sum.elim (fun _ => 1) (fun _ => 0))
        (fun
          | .inl k, _ => by
            simp only [Machine.handler, OracleComp.sumHandler, StateT.run_lift, bind_pure_comp,
              OracleComp.isCostBounded_map_iff, ProbOracleComp.sample_unifFin, Sum.elim_inl]
            exact OracleComp.IsCostBounded.query (Sum.inl k)
          | .inr u, s => hf.2 u s) ?_ sF)
    have hnoSample : ∀ {α : Type}
        {p : ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) α},
        OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) p →
        OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) p 0 := fun hp =>
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0) (fun _ => rfl)
        _).mul_of_le_of_queriesSatisfy (c := 0) hp fun
          | .inl _, h => h.elim
          | .inr _, _ => Nat.zero_le 0
    have hlift : ∀ {α : Type}
        {p : ProbOracleComp (partySpec n (AuthGMWInput n) AuthGMWOutput) α},
        OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) p 0 →
        OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
          (liftParty (NetQ := RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
            (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR n)) p) 0 := fun hp =>
      hp.interpret fun
        | .inl _ => OracleComp.IsCostBounded.query _
        | .inr _ => OracleComp.IsCostBounded.query _
    rcases q with p | ⟨⟩ | sq
    · exact hlift (hnoSample (queriesSatisfy_maliciousGMWAuthHybridHandle n wIn wOut C (.inl p) sH))
    · refine hlift ?_
      let sH' : Fin n → Bool := sH
      change OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0))
        ((Sum.inl <$> maliciousGMWAuthHybridHandle n wIn wOut C (.inr ())).run sH') 0
      rw [StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (hnoSample (queriesSatisfy_maliciousGMWAuthHybridHandle n wIn wOut C (.inr ()) sH'))
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr sq)))).bind fun _ => .pure _ 0

private theorem isQueryBounded_gmwSimFlushCorruptAux_filter {n wIn wOut : ℕ}
    (Cset : Finset (Fin n)) (a : AuthGMWState n) (L : List (Fin n)) :
    OracleComp.IsQueryBounded (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a L)
      (L.filter (fun c => decide (c ∈ Cset))).length := by
  induction L with
  | nil => exact .pure _ 0
  | cons c cs ih =>
    rw [gmwSimFlushCorruptAux, List.filter_cons]
    by_cases hc : c ∈ Cset
    · simp only [hc, decide_true, ↓reduceIte, List.length_cons]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (by omega)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem isQueryBounded_gmwSimFlushCorrupt_card {n wIn wOut : ℕ}
    (Cset : Finset (Fin n)) (a : AuthGMWState n) :
    OracleComp.IsQueryBounded (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut) Cset a)
      Cset.card := by
  have hlen : ((List.finRange n).filter (fun c => decide (c ∈ Cset))).length = Cset.card := by
    have hnd : ((List.finRange n).filter (fun c => decide (c ∈ Cset))).Nodup :=
      (List.nodup_finRange n).filter _
    have hset : ((List.finRange n).filter (fun c => decide (c ∈ Cset))).toFinset = Cset := by
      ext c
      simp
    conv_rhs => rw [← hset]
    rw [List.toFinset_card_of_nodup hnd]
  simpa only [gmwSimFlushCorrupt, hlen] using
    isQueryBounded_gmwSimFlushCorruptAux_filter (wIn := wIn) (wOut := wOut) Cset a (List.finRange n)

/-- Coalition-tight per-activation total-call (and external-query) bound for
`maliciousGMWAuthSim`: `0` when `Cset = Finset.univ`, `Cset.card + 2` otherwise. -/
theorem maliciousGMWAuthSim_isBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (maliciousGMWAuthSim n wIn wOut C κ Cset).IsBounded (gmwAuthSimExtBound Cset) := by
  refine ⟨.pure _ _, fun q b => ?_⟩
  dsimp only [maliciousGMWAuthSim, gmwAuthSimExtBound, StateT.run]
  by_cases hU : Cset = Finset.univ
  · simp only [hU, ↓reduceIte]
    rcases q with _ | ⟨⟨⟩ | ⟨⟨_, _⟩ | _⟩⟩ <;> exact .pure _ _
  · simp only [hU, ↓reduceIte]
    have hpoll : OracleComp.IsQueryBounded (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut))
        1 := ((OracleComp.IsCostBounded.query _).bind (m := 0) fun r => by
          rcases r with _ | (_ | _) <;> exact .pure _ 0).mono (by omega)
    rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩ <;> try exact .pure _ _
    · dsimp only
      split_ifs
      · refine (hpoll.bind (m := 1) fun _ => ?_).mono (by omega)
        cases x with
        | queryOpen w =>
          refine (OracleComp.IsCostBounded.bind (n := 1) (m := 0) ?_ fun _ => .pure _ 0).mono
            (by omega)
          dsimp only [gmwSimCorruptOpenReply]
          split_ifs <;> try exact .pure _ 1
          exact ((OracleComp.IsCostBounded.query (spec := probOracleSpec
              (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))) _).bind (m := 0)
            fun r => by rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0).mono (by omega)
        | _ => exact .pure _ 1
      · exact .pure _ _
    · dsimp only
      refine (hpoll.bind (m := Cset.card + 1) fun st => ?_).mono (by omega)
      cases bq with
      | abort =>
        dsimp only
        split_ifs
        · exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono
            (by omega)
        · exact .pure _ (Cset.card + 1)
      | deliverOpen _ _ =>
        refine (OracleComp.IsCostBounded.bind (n := Cset.card + 1) (m := 0) ?_
          fun _ => .pure _ 0).mono (by omega)
        have hfl := isQueryBounded_gmwSimFlushCorrupt_card (wIn := wIn) (wOut := wOut) Cset
          (gmwSimSyncHonest C Cset st.submitted b.toAuthState)
        split_ifs
        · exact hfl.bind (m := 1) fun _ =>
            ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
        · exact hfl.bind (m := 1) fun _ => .pure _ 1
        · exact .pure _ (Cset.card + 1)
      | _ => exact .pure _ (Cset.card + 1)

section RunBudgets

variable (n wIn wOut : ℕ) (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
    (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)
  (Cset : Finset (Fin n))
  (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)

/-- Reachable-run sampling budget for `(maliciousGMWAuthProtocol, A)` (`tP = 0`). -/
theorem isQueryBounded_run_maliciousGMWAuth_typedPush (κ : ℕ) (z : List Bool) {tA tZ : ℕ}
    (hA : (A κ Cset).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ) z
      fuel).IsQueryBounded (tA + fuel * max tZ tA) := by
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
    (maliciousGMWAuthProtocol_isBounded_zero n wIn wOut C κ Cset) hA hZ fuel

/-- Reachable-run sampling budget for `(fsfe, compSim (maliciousGMWAuthSim ...) A)`. -/
theorem isQueryBounded_run_fsfe_maliciousGMWAuth_typedPush (κ : ℕ) (z : List Bool) {tA tZ : ℕ}
    (hA : (A κ Cset).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ) z fuel).IsQueryBounded
      (ucCompSimBound (gmwAuthSimExtBound Cset) tA +
        fuel * max tZ (ucCompSimBound (gmwAuthSimExtBound Cset) tA)) := by
  simpa only [ucCompSimBound, Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_ucTypedPushSystem (fsfe_isBounded _ κ Cset)
      (hA.comp (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset)) hZ fuel

/-- Zero-timeout completion for real and ideal `ucTypedPushSystem` runs at `ucPullBridgeFuel`. -/
theorem eval_run_maliciousGMWAuth_typedPush_none_eq_zero (κ : ℕ) (z : List Bool)
    {bZ tA fuel₁ fuel₂ : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ Cset).IsExtQueryBounded tA) (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * gmwAuthSimExtBound Cset) ≤ fuel₂) :
    (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ) z
        fuel₁).eval none = 0 ∧
      (run (ucTypedPushSystem (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ) z fuel₂).eval none = 0 :=
  ⟨eval_run_ucTypedPushSystem_none_eq_zero _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem_none_eq_zero _ _ Cset Z κ z hZ
      (hA.comp (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded) hfuel₂⟩

end RunBudgets

end Budgets

/-! ### 2. Concrete `0`-error authenticated malicious GMW realization in `UC.TypedPush` -/

section Realization

variable (n wIn wOut : ℕ) (C : Circuit Boolean.signature (n * wIn) (n * wOut))

/-- Exact `PMF (Option Bool)` equality between `(maliciousGMWAuthProtocol, dummyAdversary)` and
`(fsfe, maliciousGMWAuthSim)` in `ucTypedPushSystem` (external-query bounds only). -/
theorem eval_run_maliciousGMWAuth_dummy_typedPush_eq (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (κ : ℕ) (z : List Bool) {bZ fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel₁ : ucPullBridgeFuel bZ 1 ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (gmwAuthSimExtBound Cset) ≤ fuel₂) :
    (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
        Cset Z κ) z fuel₁).eval =
      (run (ucTypedPushSystem (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Cset Z κ) z fuel₂).eval := by
  rw [eval_run_ucTypedPushSystem _ (dummyAdversary n _ _) Cset Z κ z hZ
      (Machine.isExtQueryBounded_id _) hfuel₁,
    eval_run_ucTypedPushSystem _ (maliciousGMWAuthSim n wIn wOut C) Cset Z κ z hZ
      (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded hfuel₂,
    exec_maliciousGMWAuth_eq]

/-- Concrete `0`-error `Game.IndistinguishableWithin` on `ucTypedPushGame` against
`dummyAdversary`, over arbitrary `{Resource : Type*}` and `Within`. -/
theorem maliciousGMWAuth_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (bZ κ r) (gmwAuthSimExtBound t.corrupted) ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) fuel₂) Within (fun _ _ => 0) :=
  ucTypedPushGame_indistinguishableWithin
    (maliciousGMWAuth_dummy_indistinguishableWithin n wIn wOut C Within)
    (fun κ r t hw => ⟨bZ κ r, 1, hZ κ r t hw, Machine.isExtQueryBounded_id _, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, gmwAuthSimExtBound t.corrupted, hZ κ r t hw,
      (maliciousGMWAuthSim_isBounded n wIn wOut C κ t.corrupted).isExtQueryBounded,
      hfuel₂ κ r t hw⟩)

section RealizationAdv

variable {AdvQ AdvR : Type}
  (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
    (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)

/-- Exact `PMF (Option Bool)` equality for any `tA`-external-query-bounded adversary `A` against
`compSim (maliciousGMWAuthSim n wIn wOut C) A` in `ucTypedPushSystem`. -/
theorem eval_run_maliciousGMWAuth_compSim_typedPush_eq (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ Cset).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel bZ (tA * gmwAuthSimExtBound Cset) ≤ fuel₂) :
    (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ) z fuel₁).eval =
      (run (ucTypedPushSystem (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ) z fuel₂).eval := by
  rw [eval_run_ucTypedPushSystem _ A Cset Z κ z hZ hA hfuel₁,
    eval_run_ucTypedPushSystem _ (compSim (maliciousGMWAuthSim n wIn wOut C) A) Cset Z κ z hZ
      (hA.comp (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded) hfuel₂,
    exec_eq_exec_dummy, exec_maliciousGMWAuth_eq, ← exec_compSim]

/-- Concrete `0`-error `Game.IndistinguishableWithin` on `ucTypedPushGame` against any
`tA`-external-query-bounded adversary `A` via `compSim (maliciousGMWAuthSim n wIn wOut C) A`. -/
theorem maliciousGMWAuth_typedPush_indistinguishableWithin {Resource : Type*}
    {tA : ℕ → ℕ} (hA : ∀ κ Cset, (A κ Cset).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (bZ κ r) (tA κ * gmwAuthSimExtBound t.corrupted) ≤ fuel₂ κ t.aux) :
    (∀ κ Cset, ((compSim (maliciousGMWAuthSim n wIn wOut C) A) κ Cset).IsExtQueryBounded
        (tA κ * gmwAuthSimExtBound Cset)) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) A fuel₁)
        (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
          (compSim (maliciousGMWAuthSim n wIn wOut C) A) fuel₂) Within (fun _ _ => 0) :=
  have hS κ Cset :=
    (hA κ Cset).comp (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded
  ⟨hS, ucTypedPushGame_indistinguishableWithin
    (maliciousGMWAuth_indistinguishableWithin n wIn wOut C A Within)
    (fun κ r t hw => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ t.corrupted, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, tA κ * gmwAuthSimExtBound t.corrupted, hZ κ r t hw,
      hS κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

/-- Polynomial-call-bounded `UC.TypedPush` realization lifted from
`maliciousGMWAuth_realizesWithin` with simulator overhead
`Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)` and `0` advantage. -/
theorem maliciousGMWAuth_typedPush_of_polyBounded {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        UC.SimPolyBound (Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)) pA pS ∧
        ∀ (Cset : Finset (Fin n))
          (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR)
          {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel : ℕ},
            ucPullBridgeFuel (pZ.eval κ) (max (pA.eval κ) (pS.eval κ)) ≤ fuel →
            Game.advantage
              (exec (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) A Cset Z κ)
                z fuel).eval
              (exec (ucTypedPushSystem (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
                S Cset Z κ) z fuel).eval ≤ 0 :=
  typedPush_of_emulatesWithin (maliciousGMWAuth_realizesWithin n wIn wOut C) A hA

end RealizationAdv

end Realization

/-! ### 3. Modular inner, outer single-session, and dynamic multi-session composition -/

section Composition

variable (n wIn wOut : ℕ) (C : Circuit Boolean.signature (n * wIn) (n * wOut))

section InnerCompose

variable {NAuthQ NAuthR : Type}
  (πAuth : Protocol n (AuthGMWInput n) AuthGMWOutput NAuthQ NAuthR)
  (SAuth : Adversary n (RoutedNetQ n (AuthGMWInput n) NAuthQ) (RoutedNetR AuthGMWOutput NAuthR)
    (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
  {qAuth : ℕ → ℕ} {εAuth : ℕ → ℕ → ℝ≥0}
  (hSAuth : ∀ κ Cset, (SAuth κ Cset).IsBounded (qAuth κ))
  (hAuth : Game.IndistinguishableWithin (ucDummyGame πAuth)
    (ucGame (fAuthGMW n (gmwCap n wIn wOut C)).toProtocol SAuth) ucWithinCalls εAuth)

include hSAuth hAuth

/-- Modular inner `fAuthGMW` substitution in `ucTypedPushGame` (dummy adversary). -/
theorem maliciousGMWAuth_compose_auth_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NAuthQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ RoutedNetR AuthGMWOutput NAuthR)) → Prop}
    {qZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hW : ∀ κ r t, Within κ r t → ucWithinCalls κ (qZ κ r) t)
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (qZ κ r) 1 ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (qZ κ r) (max 1 (qAuth κ) * gmwAuthSimExtBound t.corrupted) ≤
        fuel₂ κ t.aux) :
    (∀ κ Cset, ((compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) κ Cset).IsBounded
        (ucCompSimBound (n + 2) (qAuth κ + 1))) ∧
      (∀ κ Cset, ((compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) κ
        Cset).IsExtQueryBounded (max 1 (qAuth κ) * gmwAuthSimExtBound Cset)) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (compose (maliciousGMWAuthHybrid n wIn wOut C) πAuth)
          (dummyAdversary n _ _) fuel₁)
        (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
          (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) fuel₂)
        Within (fun κ r => εAuth κ (ucAbsorbBound (qZ κ r) (gmwHybridBudget n wIn wOut C))) := by
  obtain ⟨hSB, hInd⟩ := maliciousGMWAuth_compose_auth_dummy_indistinguishableWithin n wIn wOut C
    πAuth SAuth hSAuth hAuth Within qZ hW
  have hSext κ Cset :=
    ((hybridSim_isExtQueryBounded (hSAuth κ Cset).isExtQueryBounded).mono
      (Nat.max_comm _ _).le).comp
      (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded
  refine ⟨hSB, hSext, ucTypedPushGame_indistinguishableWithin hInd
    (fun κ r t hw => ⟨qZ κ r, 1, ucWithinCalls_to_isQueryBounded (hW κ r t hw),
      Machine.isExtQueryBounded_id _, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨qZ κ r, max 1 (qAuth κ) * gmwAuthSimExtBound t.corrupted,
      ucWithinCalls_to_isQueryBounded (hW κ r t hw), hSext κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

/-- Modular inner `fAuthGMW` substitution in `ucTypedPushGame` against any `qA`-bounded `A`. -/
theorem maliciousGMWAuth_compose_auth_typedPush_indistinguishableWithin {AdvQ AdvR : Type}
    {Resource : Type*}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NAuthQ)
      (Unit ⊕ RoutedNetR AuthGMWOutput NAuthR) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ Cset, (A κ Cset).IsBounded (qA κ))
    {Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR → Prop}
    {qZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hW : ∀ κ r t, Within κ r t → ucWithinCalls κ (qZ κ r) t)
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (qZ κ r) (qA κ) ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (qZ κ r) (qA κ * (max 1 (qAuth κ) * gmwAuthSimExtBound t.corrupted)) ≤
        fuel₂ κ t.aux) :
    (∀ κ Cset, ((compSim (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) A) κ
        Cset).IsBounded (ucCompSimBound (ucCompSimBound (n + 2) (qAuth κ + 1)) (qA κ))) ∧
      (∀ κ Cset, ((compSim (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) A) κ
        Cset).IsExtQueryBounded (qA κ * (max 1 (qAuth κ) * gmwAuthSimExtBound Cset))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (compose (maliciousGMWAuthHybrid n wIn wOut C) πAuth) A fuel₁)
        (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
          (compSim (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) A) fuel₂)
        Within (fun κ r => εAuth κ
          (ucAbsorbBound (ucAbsorbBound (qZ κ r) (qA κ)) (gmwHybridBudget n wIn wOut C))) := by
  obtain ⟨hSB, hInd⟩ := maliciousGMWAuth_compose_auth_indistinguishableWithin n wIn wOut C
    πAuth SAuth hSAuth hAuth A hA
  have hSext κ Cset := (hA κ Cset).isExtQueryBounded.comp
    (((hybridSim_isExtQueryBounded (hSAuth κ Cset).isExtQueryBounded).mono
      (Nat.max_comm _ _).le).comp
      (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded)
  refine ⟨hSB, hSext, ucTypedPushGame_indistinguishableWithin (hInd.of_within qZ hW)
    (fun κ r t hw => ⟨qZ κ r, qA κ, ucWithinCalls_to_isQueryBounded (hW κ r t hw),
      (hA κ t.corrupted).isExtQueryBounded, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨qZ κ r, qA κ * (max 1 (qAuth κ) * gmwAuthSimExtBound t.corrupted),
      ucWithinCalls_to_isQueryBounded (hW κ r t hw), hSext κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

end InnerCompose

/-- Unconditional (`0`-error) outer `UC.compose` transfer in `ucTypedPushGame`. -/
theorem maliciousGMWAuth_compose_typedPush_indistinguishableWithin
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (ρ : HybridProtocol n In Out NetQ NetR (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)))
    (A : ExecAdversary n In Out (NetQ ⊕ GMWAuthRealQ n wIn) (NetR ⊕ GMWAuthRealR n wOut) AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ Cset, (A κ Cset).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (bZ κ r) (tA κ * max 1 (gmwAuthSimExtBound t.corrupted)) ≤ fuel₂ κ t.aux) :
    (∀ κ Cset, ((compSim (hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (maliciousGMWAuthSim n wIn wOut C)) A) κ Cset).IsExtQueryBounded
        (tA κ * max 1 (gmwAuthSimExtBound Cset))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (UC.compose ρ (maliciousGMWAuthProtocol n wIn wOut C)) A fuel₁)
        (ucTypedPushGame (UC.compose ρ (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol)
          (compSim (hybridSim (maliciousGMWAuthSim n wIn wOut C)) A) fuel₂)
        Within (fun _ _ => 0) :=
  have hS κ Cset := (hA κ Cset).comp ((hybridSim_isExtQueryBounded
    (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded).mono
    (Nat.max_comm _ _).le)
  ⟨hS, ucTypedPushGame_indistinguishableWithin
    (maliciousGMWAuth_compose_indistinguishableWithin n wIn wOut C ρ A Within)
    (fun κ r t hw => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ t.corrupted, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, tA κ * max 1 (gmwAuthSimExtBound t.corrupted),
      hZ κ r t hw, hS κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

section OuterDyn

variable {SID In Out NetQ NetR : Type} [DecidableEq SID]
  (ρ : DynHybridProtocol SID n In Out NetQ NetR
    (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)))

/-- Dynamic multi-session (`composeDyn`) concrete `0`-error transfer against `dummyAdversary`
without a call budget on `ρ`, using external-query budget `max 1 (gmwAuthSimExtBound Cset)`. -/
theorem maliciousGMWAuth_composeDyn_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n In Out (RoutedNetQ n In (DynNetQ SID NetQ (GMWAuthRealQ n wIn)))
        (RoutedNetR Out (NetR ⊕ GMWAuthRealR n wOut)) → Prop}
    {bR bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hR : ∀ κ r t, Within κ r t → StaticDynRouterWithin ρ κ (bR κ r) t)
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 1 ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (bZ κ r) (max 1 (gmwAuthSimExtBound t.corrupted)) ≤ fuel₂ κ t.aux) :
    (∀ κ Cset, ((dynHybridSim (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (maliciousGMWAuthSim n wIn wOut C)) κ Cset).IsExtQueryBounded
        (max 1 (gmwAuthSimExtBound Cset))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (composeDyn ρ (maliciousGMWAuthProtocol n wIn wOut C))
          (dummyAdversary n _ _) fuel₁)
        (ucTypedPushGame (composeDyn ρ (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol)
          (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)) fuel₂) Within (fun _ _ => 0) :=
  have hS κ Cset := (dynHybridSim_isExtQueryBounded (SID := SID) (In := In) (Out := Out)
    (NetQ := NetQ) (NetR := NetR)
    (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded).mono
    (Nat.max_comm _ _).le
  ⟨hS, ucTypedPushGame_indistinguishableWithin
    ((maliciousGMWAuth_composeDyn_dummy_indistinguishableWithin n wIn wOut C ρ).of_within bR hR)
    (fun κ r t hw => ⟨bZ κ r, 1, hZ κ r t hw, Machine.isExtQueryBounded_id _, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨bZ κ r, max 1 (gmwAuthSimExtBound t.corrupted), hZ κ r t hw,
      hS κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

/-- Dynamic multi-session (`composeDyn`) concrete `0`-error transfer against `qA`-bounded `A` and
`qρ`-bounded `ρ`, returning both total-call and tightened external-query simulator budgets. -/
theorem maliciousGMWAuth_composeDyn_typedPush_indistinguishableWithin {AdvQ AdvR : Type}
    {Resource : Type*}
    (A : ExecAdversary n In Out
      (DynNetQ SID NetQ (GMWAuthRealQ n wIn)) (NetR ⊕ GMWAuthRealR n wOut) AdvQ AdvR)
    {qρ qA : ℕ → ℕ}
    (hρ : ∀ κ Cset, (ρ κ Cset).IsBounded (qρ κ)) (hA : ∀ κ Cset, (A κ Cset).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {qZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hW : ∀ κ r t, Within κ r t → ucWithinCalls κ (qZ κ r) t)
    (hfuel₁ : ∀ κ r t, Within κ r t → ucPullBridgeFuel (qZ κ r) (qA κ) ≤ fuel₁ κ t.aux)
    (hfuel₂ : ∀ κ r t, Within κ r t →
      ucPullBridgeFuel (qZ κ r) (qA κ * max 1 (gmwAuthSimExtBound t.corrupted)) ≤ fuel₂ κ t.aux) :
    (∀ κ Cset, ((compSim (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)) A) κ Cset).IsBounded
        (ucCompSimBound (2 * (n + 2) + 1) (qA κ))) ∧
      (∀ κ Cset, ((compSim (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)) A) κ
        Cset).IsExtQueryBounded (qA κ * max 1 (gmwAuthSimExtBound Cset))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame (composeDyn ρ (maliciousGMWAuthProtocol n wIn wOut C)) A fuel₁)
        (ucTypedPushGame (composeDyn ρ (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol)
          (compSim (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)) A) fuel₂)
        Within (fun _ _ => 0) := by
  obtain ⟨hSB, hInd⟩ :=
    maliciousGMWAuth_composeDyn_indistinguishableWithin n wIn wOut C ρ A hρ hA
  have hSext κ Cset := (hA κ Cset).isExtQueryBounded.comp ((dynHybridSim_isExtQueryBounded
    (maliciousGMWAuthSim_isBounded n wIn wOut C κ Cset).isExtQueryBounded).mono
    (Nat.max_comm _ _).le)
  refine ⟨hSB, hSext, ucTypedPushGame_indistinguishableWithin (hInd.of_within qZ hW)
    (fun κ r t hw => ⟨qZ κ r, qA κ, ucWithinCalls_to_isQueryBounded (hW κ r t hw),
      (hA κ t.corrupted).isExtQueryBounded, hfuel₁ κ r t hw⟩)
    (fun κ r t hw => ⟨qZ κ r, qA κ * max 1 (gmwAuthSimExtBound t.corrupted),
      ucWithinCalls_to_isQueryBounded (hW κ r t hw), hSext κ t.corrupted, hfuel₂ κ r t hw⟩)⟩

end OuterDyn

end Composition

/-! ### 4. Honest completion and wrong-circuit separation in `UC.TypedPush` -/

section HonestAndWrongSFE

/-- Exact total-call query budget of `maliciousGMWAuthHonestEnv n wIn wOut C target` (`0` coins). -/
@[expose] def gmwHonestEnvQueries (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (target : Fin n) : ℕ :=
  n + (gmwWireSpec n wIn wOut C).length + (gmwPartyOpenWires n wIn wOut C target).length + 1

/-- **Honest-run `UC.TypedPush` completion:** with `Cset = ∅`, both real
`(maliciousGMWAuthProtocol, dummyAdversary)` (at `ucPullBridgeFuel _ 1 ≤ fuel₁`) and ideal
`(fsfe (MPC.circuitFunctionality n wIn wOut C), maliciousGMWAuthSim)` (at
`ucPullBridgeFuel _ 2 ≤ fuel₂`, independent of `n`) complete to `PMF.pure (some true)`. -/
theorem eval_run_maliciousGMWAuthHonestEnv_typedPush (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (x : Fin n → BitString wIn) (target : Fin n) (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ}
    (hfuel₁ : ucPullBridgeFuel (gmwHonestEnvQueries n wIn wOut C target) 1 ≤ fuel₁)
    (hfuel₂ : ucPullBridgeFuel (gmwHonestEnvQueries n wIn wOut C target) 2 ≤ fuel₂) :
    (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) ∅
        (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ) z fuel₁).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) ∅
        (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ) z fuel₂).eval =
        PMF.pure (some true) := by
  have hZ : ProbOracleComp.IsQueryBounded (maliciousGMWAuthHonestEnv n wIn wOut C x target κ z)
      (gmwHonestEnvQueries n wIn wOut C target) :=
    ucWithinCalls_to_isQueryBounded
      (test := ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, z⟩)
      (maliciousGMWAuthHonestEnv_isQueryBounded n wIn wOut C x target κ z)
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h => by
    have : target ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ target
    exact Finset.notMem_empty target this
  have hbound : gmwAuthSimExtBound (n := n) ∅ = 2 := by simp [gmwAuthSimExtBound, hne]
  have hR : (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
      ∅ (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ) z fuel₁).eval =
      PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem _ (dummyAdversary n _ _) ∅ _ κ z hZ
        (Machine.isExtQueryBounded_id _) hfuel₁,
      eval_exec_maliciousGMWAuthHonestEnv, PMF.pure_map]
  have heq := eval_run_maliciousGMWAuth_dummy_typedPush_eq n wIn wOut C ∅
    (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ z hZ hfuel₁ (hbound ▸ hfuel₂)
  exact ⟨hR, heq.symm.trans hR⟩

section WrongSFE

variable {n wIn wOut : ℕ} (C : Circuit Boolean.signature (n * wIn) (n * wOut))
  (g : (Fin n → BitString wIn) → (Fin n → BitString wOut))
  (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
    (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))

/-- **Wrong-circuit `UC.TypedPush` separation (`= 1` advantage):** whenever `g x target ≠
MPC.circuitFunctionality n wIn wOut C x target`, `maliciousGMWAuthHonestEnv` achieves advantage `1`
against every simulator `S` (with no query-bound assumption) and every ideal fuel `fuel₂ : ℕ`. -/
theorem advantage_maliciousGMWAuth_wrongSFE_typedPush_eq_one (x : Fin n → BitString wIn)
    (target : Fin n) (hne : g x target ≠ MPC.circuitFunctionality n wIn wOut C x target)
    (κ : ℕ) (z : List Bool) {fuel₁ : ℕ}
    (hfuel₁ : ucPullBridgeFuel (gmwHonestEnvQueries n wIn wOut C target) 1 ≤ fuel₁)
    (fuel₂ : ℕ) :
    Game.advantage
      (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
        (fun _ _ => fuel₁) ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, z⟩ κ)
      (ucTypedPushGame (fsfe g).toProtocol S (fun _ _ => fuel₂)
        ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, z⟩ κ) = 1 := by
  have hR : ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
      (fun _ _ => fuel₁) ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, z⟩ κ =
      PMF.pure true := by
    rw [ucTypedPushGame, typedPushGame, eval_exec,
      (eval_run_maliciousGMWAuthHonestEnv_typedPush n wIn wOut C x target κ z hfuel₁ le_rfl).1,
      PMF.pure_map, Option.getD_some]
  have hI : ucTypedPushGame (fsfe g).toProtocol S (fun _ _ => fuel₂)
      ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false (fsfe g).toProtocol S ∅ _ κ z
      (eval_exec_fsfe_maliciousGMWAuthHonestEnv_ne C g S x target hne κ z) fuel₂
  rw [hR, hI]
  exact Game.advantage_pure_of_ne (by decide)

/-- Concrete `Game.IndistinguishableWithin` refutation on `ucTypedPushGame` against any wrong
`fsfe g`, for every simulator `S` (with no query-bound assumption), arbitrary `fuel₂`, and
`ε κ r < 1`. -/
theorem not_indistinguishableWithin_maliciousGMWAuth_wrongSFE_typedPush {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (x : Fin n → BitString wIn) (target : Fin n)
    (hne : g x target ≠ MPC.circuitFunctionality n wIn wOut C x target)
    (aux : List Bool) {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hw : Within κ r ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, aux⟩)
    (hfuel₁ : ucPullBridgeFuel (gmwHonestEnvQueries n wIn wOut C target) 1 ≤ fuel₁ κ aux)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (fsfe g).toProtocol S fuel₂) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r
    ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, aux⟩ hw ?_
  have hadv := advantage_maliciousGMWAuth_wrongSFE_typedPush_eq_one C g S x target hne κ aux
    hfuel₁ (fuel₂ κ aux)
  simp only [ucTypedPushGame] at hadv ⊢
  rwa [hadv]

end WrongSFE

end HonestAndWrongSFE

/-! ### 5. Abort separation and sharp fuel-threshold witnesses -/

section AbortAndSharpness

/-- **Exact single-step fuel sharpness for `gmwAbortEnv` (`6` vs. `7` steps):**
under `dummyAdversary` with `i ∉ Cset` and `Cset.Nonempty`, `gmwAbortEnv n wIn wOut i` times out
with probability `1` for every `fuel ≤ 6` and completes with `PMF.pure (some true)` for `fuel ≥ 7`
(strictly tighter than `ucPullBridgeFuel 2 1 = 9`). -/
theorem eval_run_gmwAbortEnv_real_typedPush_sharp {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Cset : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ Cset) (hC : Cset.Nonempty) (κ : ℕ) (z : List Bool) :
    (∀ fuel ≤ 6,
      (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
        Cset (gmwAbortEnv n wIn wOut i) κ) z fuel).eval = PMF.pure none) ∧
      (∀ fuel, 7 ≤ fuel →
        (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
          Cset (gmwAbortEnv n wIn wOut i) κ) z fuel).eval = PMF.pure (some true)) := by
  refine ⟨fun fuel hle => ?_, fun fuel hge => ?_⟩
  · have hmin : HasMinDummySteps (gmwAbortEnv n wIn wOut i κ z) 6 := fun _ _ => rfl
    exact eval_run_ucTypedPushSystem_dummy_eq_none _ Cset _ κ z hmin hle
  · have hcost : OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 2 * (1 + 1))))
        (gmwAbortEnv n wIn wOut i κ z) 6 := by
      dsimp only [gmwAbortEnv, queryAdv, queryParty]
      refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono ?_
      simp only [Sum.elim_inr, Sum.elim_inl]
      omega
    rw [eval_run_ucTypedPushSystem_of_cost _ (dummyAdversary n _ _) Cset _ κ z hcost
        (Machine.isExtQueryBounded_id _) hge,
      eval_exec_gmwAbortEnv_real C hi hC κ z, PMF.pure_map]

section AbortSep

variable {n wIn wOut : ℕ} (C : Circuit Boolean.signature (n * wIn) (n * wOut))
  (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
    (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))

/-- **Abort separation in `UC.TypedPush` (`= 1` advantage):** whenever `i ∉ Cset`, `Cset.Nonempty`,
`7 ≤ fuel₁`, and `S` makes `0` external queries per activation, `gmwAbortEnv` separates
`maliciousGMWAuthProtocol` from `fsfe` with advantage `1` at every ideal fuel `fuel₂ : ℕ`. -/
theorem advantage_gmwAbortEnv_zeroCall_typedPush_eq_one {Cset : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ Cset) (hC : Cset.Nonempty) {κ fuel₁ : ℕ} (h0 : (S κ Cset).IsExtQueryBounded 0)
    (hfuel₁ : 7 ≤ fuel₁) (fuel₂ : ℕ) (z : List Bool) :
    Game.advantage
      (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
        (fun _ _ => fuel₁) ⟨Cset, gmwAbortEnv n wIn wOut i, z⟩ κ)
      (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol S
        (fun _ _ => fuel₂) ⟨Cset, gmwAbortEnv n wIn wOut i, z⟩ κ) = 1 := by
  have hR : ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
      (fun _ _ => fuel₁) ⟨Cset, gmwAbortEnv n wIn wOut i, z⟩ κ = PMF.pure true := by
    rw [ucTypedPushGame, typedPushGame, eval_exec,
      (eval_run_gmwAbortEnv_real_typedPush_sharp C hi hC κ z).2 fuel₁ hfuel₁,
      PMF.pure_map, Option.getD_some]
  have hI : ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol S
      (fun _ _ => fuel₂) ⟨Cset, gmwAbortEnv n wIn wOut i, z⟩ κ = PMF.pure false :=
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ S Cset _ κ z
      (eval_exec_gmwAbortEnv_ideal_zero _ S h0 z) fuel₂
  rw [hR, hI]
  exact Game.advantage_pure_of_ne (by decide)

/-- Concrete `Game.IndistinguishableWithin` refutation of any `0`-external-query simulator `S` on
`ucTypedPushGame` over any `Within` admitting `gmwAbortEnv`, `7 ≤ fuel₁ κ aux`, arbitrary `fuel₂`,
and `ε κ r < 1`. -/
theorem not_indistinguishableWithin_maliciousGMWAuth_zeroCall_typedPush {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} {Cset : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ Cset) (hC : Cset.Nonempty) (aux : List Bool) {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hw : Within κ r ⟨Cset, gmwAbortEnv n wIn wOut i, aux⟩)
    (h0 : (S κ Cset).IsExtQueryBounded 0) (hfuel₁ : 7 ≤ fuel₁ κ aux) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) fuel₁)
      (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol S fuel₂)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨Cset, gmwAbortEnv n wIn wOut i, aux⟩ hw ?_
  have hadv := advantage_gmwAbortEnv_zeroCall_typedPush_eq_one C S hi hC h0 hfuel₁ (fuel₂ κ aux) aux
  simp only [ucTypedPushGame] at hadv ⊢
  rwa [hadv]

end AbortSep

/-- **Exact all-`bZ` real-side sharpness of `ucPullBridgeFuel bZ 1 = 4 * bZ + 1`:**
`repeatPushProbeEnv q bZ` makes at most `bZ` calls, times out (`PMF.pure none`) below
`ucPullBridgeFuel bZ 1` (advantage `1` against `(fsfe, maliciousGMWAuthSim)` at sufficient `fuel₂`),
and completes with `PMF.pure (some true)` from `ucPullBridgeFuel bZ 1` on (advantage `0`). -/
theorem maliciousGMWAuth_typedPush_fuel_sharpness (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (q : GMWAuthRealQ n wIn) (bZ κ : ℕ) (z : List Bool) :
    let env : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) := repeatPushProbeEnv q bZ
    ucWithinCalls κ bZ ⟨Cset, env, z⟩ ∧
      (∀ fuel < ucPullBridgeFuel bZ 1,
        (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
          Cset env κ) z fuel).eval = PMF.pure none) ∧
      (∀ fuel, ucPullBridgeFuel bZ 1 ≤ fuel →
        (run (ucTypedPushSystem (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
          Cset env κ) z fuel).eval = PMF.pure (some true)) ∧
      (∀ fuel₁ < ucPullBridgeFuel bZ 1, ∀ fuel₂,
        ucPullBridgeFuel bZ (gmwAuthSimExtBound Cset) ≤ fuel₂ →
        Game.advantage
          (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
            (fun _ _ => fuel₁) ⟨Cset, env, z⟩ κ)
          (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
            (maliciousGMWAuthSim n wIn wOut C) (fun _ _ => fuel₂) ⟨Cset, env, z⟩ κ) = 1) ∧
      (∀ fuel₁, ucPullBridgeFuel bZ 1 ≤ fuel₁ → ∀ fuel₂,
        ucPullBridgeFuel bZ (gmwAuthSimExtBound Cset) ≤ fuel₂ →
        Game.advantage
          (ucTypedPushGame (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
            (fun _ _ => fuel₁) ⟨Cset, env, z⟩ κ)
          (ucTypedPushGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
            (maliciousGMWAuthSim n wIn wOut C) (fun _ _ => fuel₂) ⟨Cset, env, z⟩ κ) = 0) := by
  intro env
  have hcalls : ucWithinCalls κ bZ ⟨Cset, env, z⟩ :=
    repeatPushProbeEnv_isQueryBounded q bZ κ z
  have hZ : ProbOracleComp.IsQueryBounded (env κ z) bZ :=
    ucWithinCalls_to_isQueryBounded hcalls
  obtain ⟨hlt, hge⟩ :=
    eval_run_repeatPushProbeEnv_dummy (maliciousGMWAuthProtocol n wIn wOut C) Cset q κ z bZ
  have hI : ∀ fuel₂, ucPullBridgeFuel bZ (gmwAuthSimExtBound Cset) ≤ fuel₂ →
      (run (ucTypedPushSystem (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C) Cset (repeatPushProbeEnv q bZ) κ) z fuel₂).eval =
        PMF.pure (some true) :=
    fun fuel₂ hf₂ => (eval_run_maliciousGMWAuth_dummy_typedPush_eq n wIn wOut C Cset env κ z
      hZ le_rfl hf₂).symm.trans (hge _ le_rfl)
  refine ⟨hcalls, hlt, hge, fun fuel₁ hf₁ fuel₂ hf₂ => ?_, fun fuel₁ hf₁ fuel₂ hf₂ => ?_⟩
  · simp only [env, ucTypedPushGame, typedPushGame, eval_exec, hlt fuel₁ hf₁, hI fuel₂ hf₂,
      PMF.pure_map, Option.getD_none, Option.getD_some]
    exact Game.advantage_pure_of_ne (by decide)
  · simp only [env, ucTypedPushGame, typedPushGame, eval_exec, hge fuel₁ hf₁, hI fuel₂ hf₂,
      PMF.pure_map, Option.getD_some, Game.advantage_self]

end AbortAndSharpness

/-! ### 6. Closed non-vacuity and boundary witnesses -/

private def gmwTypedPushAnd2 : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, fun s => if s = 0 then .input 0 else .input 1⟩
  outputs := fun _ => .gate 0

/- Witness 1: 2-party AND honest completion in `UC.TypedPush` and sampling budget. -/
private example (x : Fin 2 → BitString 1) (target : Fin 2) (κ : ℕ) (z : List Bool) :
    let q := gmwHonestEnvQueries 2 1 1 gmwTypedPushAnd2 target
    let env := maliciousGMWAuthHonestEnv 2 1 1 gmwTypedPushAnd2 x target
    MPC.circuitFunctionality 2 1 1 gmwTypedPushAnd2 x target 0 = (x 0 0 && x 1 0) ∧
      (run (ucTypedPushSystem (maliciousGMWAuthProtocol 2 1 1 gmwTypedPushAnd2)
          (dummyAdversary 2 _ _) ∅ env κ) z (ucPullBridgeFuel q 1)).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (fsfe (MPC.circuitFunctionality 2 1 1 gmwTypedPushAnd2)).toProtocol
          (maliciousGMWAuthSim 2 1 1 gmwTypedPushAnd2) ∅ env κ) z
        (ucPullBridgeFuel q 2)).eval = PMF.pure (some true) ∧
      (run (ucTypedPushSystem (maliciousGMWAuthProtocol 2 1 1 gmwTypedPushAnd2)
          (dummyAdversary 2 _ _) ∅ env κ) z (ucPullBridgeFuel q 1)).IsQueryBounded
        (1 + ucPullBridgeFuel q 1 * max q 1) := by
  intro q env
  obtain ⟨hR, hI⟩ :=
    eval_run_maliciousGMWAuthHonestEnv_typedPush 2 1 1 gmwTypedPushAnd2 x target κ z le_rfl le_rfl
  have hD : (dummyAdversary 2 (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1) κ ∅).IsBounded 1 := by
    simpa only [Polynomial.eval_one] using
      dummyAdversary_polyBounded 2 (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1) κ ∅
  exact ⟨rfl, hR, hI, isQueryBounded_run_maliciousGMWAuth_typedPush 2 1 1 gmwTypedPushAnd2
    (dummyAdversary 2 _ _) ∅ env κ z hD
    (maliciousGMWAuthHonestEnv_isQueryBounded 2 1 1 gmwTypedPushAnd2 x target κ z) _⟩

/- Witness 2: 2-party abort probe (`6` vs. `7` sharpness + `0`-query simulator refutation). -/
private example
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1))
    (h0 : (S 0 {0}).IsExtQueryBounded 0) (fuel₂ : ℕ → List Bool → ℕ) :
    let P := maliciousGMWAuthProtocol 2 1 1 gmwTypedPushAnd2
    (run (ucTypedPushSystem P (dummyAdversary 2 _ _) {0} (gmwAbortEnv 2 1 1 1) 0) [] 6).eval =
        PMF.pure none ∧
      (run (ucTypedPushSystem P (dummyAdversary 2 _ _) {0} (gmwAbortEnv 2 1 1 1) 0) [] 7).eval =
        PMF.pure (some true) ∧
      ¬ Game.IndistinguishableWithin (ucTypedPushGame P (dummyAdversary 2 _ _) fun _ _ => 7)
        (ucTypedPushGame (fsfe (MPC.circuitFunctionality 2 1 1 gmwTypedPushAnd2)).toProtocol
          S fuel₂) ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro P
  have hi : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hC : ({0} : Finset (Fin 2)).Nonempty := ⟨0, by decide⟩
  obtain ⟨h6, h7⟩ := eval_run_gmwAbortEnv_real_typedPush_sharp gmwTypedPushAnd2 hi hC 0 []
  exact ⟨h6 6 le_rfl, h7 7 le_rfl,
    not_indistinguishableWithin_maliciousGMWAuth_zeroCall_typedPush gmwTypedPushAnd2 S hi hC []
      (r := 2) (gmwAbortEnv_withinCalls {0} 1 [] le_rfl) h0 le_rfl (by norm_num)⟩

/- Witness 3: wrong-circuit separation and all-`bZ` sharpness at `bZ = 2` (`8` vs. `9`). -/
private example
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1))
    (fuel₂ : ℕ → List Bool → ℕ) :
    let P := maliciousGMWAuthProtocol 2 1 1 gmwTypedPushAnd2
    let qH := gmwHonestEnvQueries 2 1 1 gmwTypedPushAnd2 0
    let qP : GMWAuthRealQ 2 1 := .inr (.inl ())
    let gWrong : (Fin 2 → BitString 1) → Fin 2 → BitString 1 := fun _ _ _ => false
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame P (dummyAdversary 2 _ _) fun _ _ => ucPullBridgeFuel qH 1)
        (ucTypedPushGame (fsfe gWrong).toProtocol S fuel₂)
        ucWithinCalls (fun _ _ => (1 : ℝ≥0) / 2) ∧
      (run (ucTypedPushSystem P (dummyAdversary 2 _ _) {0} (repeatPushProbeEnv qP 2) 0) []
        8).eval = PMF.pure none ∧
      (run (ucTypedPushSystem P (dummyAdversary 2 _ _) {0} (repeatPushProbeEnv qP 2) 0) []
        9).eval = PMF.pure (some true) := by
  intro P qH qP gWrong
  have hne : gWrong (fun _ _ => true) (0 : Fin 2) ≠
      MPC.circuitFunctionality 2 1 1 gmwTypedPushAnd2 (fun _ _ => true) 0 :=
    fun h => Bool.false_ne_true (congrFun h 0)
  obtain ⟨_, hlt, hge, _, _⟩ :=
    maliciousGMWAuth_typedPush_fuel_sharpness 2 1 1 gmwTypedPushAnd2 {0} qP 2 0 []
  exact ⟨not_indistinguishableWithin_maliciousGMWAuth_wrongSFE_typedPush gmwTypedPushAnd2 gWrong S
      (fun _ _ => true) 0 hne [] (r := qH)
      (maliciousGMWAuthHonestEnv_isQueryBounded 2 1 1 gmwTypedPushAnd2 _ 0 0 []) le_rfl
      (by norm_num),
    hlt 8 (by decide), hge 9 (by decide)⟩

/- Witness 4: non-vacuous inner `fAuthGMW` substitution in `ucTypedPushGame`. -/
private example :
    let πAuth := (fAuthGMW 2 (gmwCap 2 1 1 gmwTypedPushAnd2)).toProtocol
    let SAuth := dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose (maliciousGMWAuthHybrid 2 1 1 gmwTypedPushAnd2) πAuth)
        (dummyAdversary 2 _ _) fun _ _ => ucPullBridgeFuel 2 1)
      (ucTypedPushGame (fsfe (MPC.circuitFunctionality 2 1 1 gmwTypedPushAnd2)).toProtocol
        (compSim (maliciousGMWAuthSim 2 1 1 gmwTypedPushAnd2) (hybridSim SAuth))
        fun _ _ => ucPullBridgeFuel 2 4)
      (fun κ (_ : Unit) test => ucWithinCalls κ 2 test) (fun _ _ => 0) := by
  intro πAuth SAuth
  have hSAuth : ∀ κ Cset, (SAuth κ Cset).IsBounded 1 := fun κ Cset => by
    simpa only [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ Cset
  have hAuth : Game.IndistinguishableWithin (ucDummyGame πAuth) (ucGame πAuth SAuth)
      ucWithinCalls (fun _ _ => 0) := fun _ _ _ _ => by
    dsimp only [ucDummyGame, SAuth]
    rw [Game.advantage_self]
  obtain ⟨_, _, hInd⟩ := maliciousGMWAuth_compose_auth_dummy_typedPush_indistinguishableWithin
    2 1 1 gmwTypedPushAnd2 πAuth SAuth hSAuth hAuth (qZ := fun _ _ => 2)
    (fuel₁ := fun _ _ => ucPullBridgeFuel 2 1) (fuel₂ := fun _ _ => ucPullBridgeFuel 2 4)
    (fun _ _ _ hw => hw) (fun _ _ _ _ => le_rfl) fun _ _ test _ => by
      have hcard : test.corrupted.card ≤ 2 := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ test.corrupted
      dsimp only [gmwAuthSimExtBound, ucPullBridgeFuel]
      simp only [max_self, one_mul]
      split_ifs <;> omega
  exact hInd

end Cslib.Crypto.Protocols.UC.TypedPush

end
