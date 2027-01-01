/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.TypedPushBudgets.OfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBC
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Query Budgets, Tightness, and Fuel Sharpness for `ReactiveSFE.OfBC` in `UC.TypedPush`

Original library formalization (no cited external theorem; intermediate step toward `#1212` and
`#5285`) supplying concrete, `κ`-independent per-activation query and total-call budgets for
`reactiveSFEProtocolOfBC`, `authGMWSimWordOfBC`, `reactiveSFESimOfBC`, and the single-party
2-round stateful 1-bit latch honest environment `reactiveSFEOfBCLatch1Env`, together with
single-party all-state budget exactness and single-query ideal-side scheduler-fuel sharpness in the
embedded `UC.TypedPush.ucTypedPushSystem` pull bridge. Security, `RuntimeBudget`, `Profile.execCut`,
closed `IsPPT`, and 2-round honest-completion lifts live in the parent module
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/ReactiveSFE/TypedPushOfBC.lean`.

## Model and scope

* **Embedded pull bridge only (`#5285`).** Fuel-sharpness statements apply strictly to the
  pull-embedded wrappers inside `ucTypedPushSystem` (not native push components or interactive
  Turing machine UC [Canetti2020]) and reflect scheduler timeouts, not protocol attacks. Generic
  one-query real-side `4`-vs-`5` sharpness is reused directly from `UC.TypedPush.Concrete`
  (`pushProbeEnv`, `eval_run_typedPush_pushProbeEnv_four`,
  `eval_run_typedPush_pushProbeEnv_five`).
* **Constant protocol budget and linear simulator budgets.** Because `authGMWHybridWordOfBC`'s
  party handler is pure, `reactiveSFEProtocolOfBC` inherits the sufficient constant-in-`κ`
  total-call budget `authGMWBCProtocolBudget n` (independent of `cfg` and `C`; not claimed
  minimal). Weighted per-query costs via `Machine.isCostBounded_runFrom` and
  `AuthGMWSimWordState.QueryWeights` yield the linear,
  `κ`/`cfg`/`C`-independent external-query budget `reactiveSFESimOfBCExtBudget n Cset` (`0` at
  `Cset = Finset.univ`, `3` at `n = 1, Cset = ∅`, `2` at `n ≥ 2, Cset = ∅`, and
  `max 3 (Cset.card + 1)` otherwise) instead of a cubic product of layer budgets, because
  `AuthGMWSim.forCorrupt` emits only `.commitInput`/`.gate`/`.openTo` (`0` ideal queries in
  `reactiveSFESim`) and `AuthGMWBCRelay.relaySyncPeers` emits `startOpen` only for `j ∈ Cset` (`0`
  queries or coins in `authGMWSimWord`). Exactness is proved at `Cset = Finset.univ` (`0`) and at
  `n = 1, Cset = ∅` when `0 < cfg.maxRounds κ`; for `n ≥ 2` and `Cset ≠ Finset.univ`, both
  `authGMWSimWordOfBCExtBudget` and `reactiveSFESimOfBCExtBudget` are stated as sufficient upper
  bounds.
* **Single-query fuel-gap scope.** At `Cset = Finset.univ` (all `n`, including `n = 0`), the ideal
  run finishes at exact fuel `3 = ucPullBridgeFuel 1 0` while the real run needs `5`. At
  `n = 1, Cset = ∅` (`0 < cfg.maxRounds κ`), `startOpen 0 0 0` from the idle initial state finishes
  at exact ideal fuel `7 = ucPullBridgeFuel 1 2` (vs. `5` real); `9 = ucPullBridgeFuel 1 3` remains
  sufficient from the idle state because the third query requires `zeroCommitted = true` and
  `0 ∈ ready`.

## Main definitions

In `Cslib.Crypto.Protocols.UC` (with `authGMWSimWordOfBCExtBudget` re-exported from
`AuthGMWMultiParty.TypedPushBudgets.OfBC`):

* `reactiveSFESimOfBCExtBudget`, `reactiveSFESimOfBCCallBudget`: per-activation external-query and
  total-call budgets for `reactiveSFESimOfBC`.
* `reactiveSFEOfBCLatch1Cfg`, `reactiveSFEOfBCLatch1Circuit`, `reactiveSFEOfBCLatch1Env`:
  single-party 2-round stateful 1-bit latch parameters, circuit, and 47-query honest environment.

## Main results

In `Cslib.Crypto.Protocols.UC` (with `authGMWSimWordOfBC_isExtQueryBounded` re-exported from
`AuthGMWMultiParty.TypedPushBudgets.OfBC`):

* `reactiveSFEProtocolOfBC_isBounded`, `reactiveSFESimOfBC_isExtQueryBounded`,
  `reactiveSFESimOfBC_isBounded`, `isQueryBounded_run_fReactiveSFE_compSim_ofBC_typedPush`.
* `not_isExtQueryBounded_two_reactiveSFESimOfBC_one`,
  `reactiveSFEOfBC_one_startOpen_ideal_fuel_sharpness`,
  `reactiveSFEOfBC_univ_ideal_fuel_sharpness`.
* `isCostBounded_reactiveSFEOfBCLatch1Env`, `isQueryBounded_reactiveSFEOfBCLatch1Env`,
  `hasMinDummySteps_reactiveSFEOfBCLatch1Env`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4: single-token
  activation and UC emulation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.TypedPush hiding exec run

/-! ### 1. Concrete query and total-call budgets -/

/-- Per-activation external-query budget of `reactiveSFESimOfBC n cfg C κ Cset` (constant in `κ`
and independent of `cfg` and `C`). -/
@[expose] def reactiveSFESimOfBCExtBudget (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if n = 1 then 3
  else if Cset = ∅ then 2
  else max 3 (Cset.card + 1)

/-- Sufficient per-activation total-call budget (external queries plus private coin draws) of
`reactiveSFESimOfBC n cfg C κ Cset` over arbitrary states. At `Cset = Finset.univ` and `n ≥ 2`,
the `1` accounts for a single `unifBool` draw in `simPairBackdoorWord` on off-image pairwise
states; whenever `Cset ≠ Finset.univ`, this equals `reactiveSFESimOfBCExtBudget n Cset`. -/
@[expose] def reactiveSFESimOfBCCallBudget (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  max (reactiveSFESimOfBCExtBudget n Cset) (if 2 ≤ n then 1 else 0)

section BudgetProofs

private def reactiveSFEQueryWeightsSimple {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) :
    AuthGMWSimWordState.QueryWeights :=
  ⟨coin, 0, 1, 1, Cset.card + 1, 2, 1⟩

private def reactiveSFERealCost {n : ℕ} (wt : AuthGMWSimWordState.QueryWeights) :
    ReactiveSFERealQ n → ℕ
  | .inr (.inr iq) => wt.ideal iq
  | _ => 0

private theorem isCostBounded_reactiveSFESim_simple {n : ℕ} (coin : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    ((reactiveSFESimHandle n cfg C κ Cset q).run s).IsCostBounded
      (Sum.elim (fun _ => coin) fun _ => 1)
      (reactiveSFERealCost (reactiveSFEQueryWeightsSimple coin Cset) q) := by
  let c : ℕ ⊕ ReactiveSFEIdealQ n → ℕ := Sum.elim (fun _ => coin) fun _ => 1
  have hq (nq : ReactiveSFEIdealQ n) :
      (queryNet (NetR := ReactiveSFEIdealR n) nq).IsCostBounded c 1 :=
    OracleComp.IsCostBounded.query (Sum.inr nq)
  have hpoll (r : ℕ) : (reactiveSFEPollSubmitted n r).IsCostBounded c 1 :=
    (hq _).bind_zero_right fun rep => by rcases rep with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | (⟨_, x⟩ | bq) <;> try exact .pure _ 0
  · dsimp only [reactiveSFESimHandle, StateT.run, reactiveSFERealCost]
    split_ifs <;> try exact .pure _ _
    cases x with
    | queryOpen w =>
      refine OracleComp.IsCostBounded.bind_pure ?_
      dsimp only [reactiveSFECorruptOpenReply]
      split_ifs <;> try exact .pure _ _
      exact (hq _).bind_zero_right fun rep => by
        rcases rep with (_ | (_ | _)) | _ <;> exact .pure _ 0
    | _ => exact .pure _ 0
  · dsimp only [reactiveSFESimHandle, StateT.run, reactiveSFERealCost]
    split_ifs <;> try exact .pure _ _
    dsimp only [reactiveSFESimBack]
    cases bq <;> dsimp only [reactiveSFEBackQWire?] <;> split_ifs <;> try exact .pure _ _
    · exact (hpoll _).bind_pure
    · exact (hpoll _).bind_pure
    · refine ((hpoll _).bind (m := Cset.card) fun _ => .bind_pure ?_).mono (Nat.add_comm 1 _).le
      dsimp only [reactiveSFEDeliverWireSync, reactiveSFEFlushCorrupt]
      split_ifs <;> try exact .pure _ _
      simpa only [Nat.mul_one] using isCostBounded_foldlM_corrupt Cset 1 _ fun _ _ =>
        (hq _).bind_pure
    · refine (hpoll _).bind (m := 1) fun _ => .bind_pure ?_
      dsimp only [reactiveSFEDeliverOpenSync]
      split_ifs <;> first | exact (hq _).bind_pure | exact .pure _ _
    · exact (hq _).bind_pure

private theorem cost_reactiveSFESimOfBC (coin n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
    (s : (reactiveSFESimOfBC n cfg C κ Cset).State) :
    (((reactiveSFESimOfBC n cfg C κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => coin) fun _ => 1)
      (authGMWBCRelayCap (reactiveSFEQueryWeightsSimple coin Cset) n Cset) := by
  let wt := reactiveSFEQueryWeightsSimple coin Cset
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (isCostBounded_reactiveSFESim_simple coin cfg C κ Cset) ?_ s.2)
  rcases q with p | (⟨⟩ | sq)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p)))).mono (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl ()))))).mono (Nat.zero_le _)
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, liftSubNet]
    refine OracleComp.IsCostBounded.interpret (cost := Sum.elim (fun _ => coin) wt.ideal)
      (fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr iq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr iq))))) ?_
    have hsm : ∀ {σ : Type} (x : StateT σ (ProbOracleComp (AuthGMWSim.IdealNetSpec n))
        (AuthGMWBCRealR n)) (st : σ),
        ((fun r => (Sum.inr (Sum.inr r) :
          RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n))) <$> x) st =
          (fun p => (Sum.inr (Sum.inr p.1), p.2)) <$> x.run st := fun _ _ => StateT.run_map ..
    rw [hsm, OracleComp.isCostBounded_map_iff]
    exact (isCostBounded_authGMWSimWordOfBC wt _ κ Cset sq s.1).mono
      (authGMWBCRealCost_le_cap wt Cset sq)

/-- Sufficient constant-in-`κ` total-call budget `authGMWBCProtocolBudget n` for
`reactiveSFEProtocolOfBC n cfg C κ Cset` (all `n : ℕ`, independent of `cfg` and `C`; not claimed
minimal). Because `authGMWHybridWordOfBC`'s party handler is pure, `reactiveSFEHybrid`'s party-port
calls incur zero coin draws and do not multiply the budget by `reactiveSFEHybridBudget`. Pass to
`TypedPush.isQueryBounded_run_ucTypedPushSystem` for real-side reachable-run sampling budgets. -/
theorem reactiveSFEProtocolOfBC_isBounded (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveSFEProtocolOfBC n cfg C κ Cset).IsBounded (authGMWBCProtocolBudget n) :=
  isBounded_compose_authGMWWordProtocolOfBC (reactiveSFEHybrid n cfg C) (reactiveSFECap n cfg C) κ
    Cset (.pure _ 0) (fun ⟨_, x⟩ _ => by
      cases x <;> dsimp only [reactiveSFEHybrid, reactiveSFEHybridHandle, StateT.run] <;>
        split_ifs <;> try exact .pure _ 0
      all_goals
        simpa only [Nat.mul_zero] using (OracleComp.IsCostBounded.mapM (n := 0) fun _ _ =>
          OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure)
    (fun ⟨⟩ _ => .pure _ 0)

/-- Every activation of `reactiveSFESimOfBC n cfg C κ Cset` makes at most
`reactiveSFESimOfBCExtBudget n Cset` external ideal-network queries (all `n : ℕ`, `cfg`, `C`, `κ`,
`Cset`; private coin draws are uncharged). -/
theorem reactiveSFESimOfBC_isExtQueryBounded (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveSFESimOfBC n cfg C κ Cset).IsExtQueryBounded (reactiveSFESimOfBCExtBudget n Cset) := by
  intro q s
  have hcard : Cset.card ≤ n := (Finset.card_le_univ Cset).trans_eq (Fintype.card_fin n)
  refine (cost_reactiveSFESimOfBC 0 n cfg C κ Cset q s).mono ?_
  simp only [authGMWBCRelayCap, reactiveSFEQueryWeightsSimple, reactiveSFESimOfBCExtBudget,
    Nat.mul_zero]
  split_ifs <;> simp_all

/-- Every activation (and initialization) of `reactiveSFESimOfBC n cfg C κ Cset` makes at most
`reactiveSFESimOfBCCallBudget n Cset` total calls (external queries plus private coin draws), for
all `n : ℕ`, `cfg`, `C`, `κ`, and `Cset`. -/
theorem reactiveSFESimOfBC_isBounded (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveSFESimOfBC n cfg C κ Cset).IsBounded (reactiveSFESimOfBCCallBudget n Cset) := by
  have hinit : (reactiveSFESimOfBC n cfg C κ Cset).init.IsQueryBounded
      (reactiveSFESimOfBCCallBudget n Cset) := by
    match n with
    | 0 | 1 | _ + 2 =>
      simp only [reactiveSFESimOfBC, compSim, Machine.comp, hybridSim, hybridSimMachine,
        authGMWSimWordOfBC, reactiveSFESim, pure_bind]
      exact .pure _ _
  refine ⟨hinit, fun q s => ?_⟩
  have h1 : (Sum.elim (fun _ => (1 : ℕ)) fun _ => 1 : ℕ ⊕ ReactiveSFEIdealQ n → ℕ) = fun _ => 1 :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have h := cost_reactiveSFESimOfBC 1 n cfg C κ Cset q s
  rw [h1] at h
  have hcard : Cset.card ≤ n := (Finset.card_le_univ Cset).trans_eq (Fintype.card_fin n)
  refine h.mono ?_
  simp only [authGMWBCRelayCap, reactiveSFEQueryWeightsSimple, reactiveSFESimOfBCCallBudget,
    reactiveSFESimOfBCExtBudget, Nat.mul_zero, Nat.mul_one]
  split_ifs <;> simp_all

/-- Simplified ideal-side reachable-run sampling-call budget for `fReactiveSFE` under
`compSim (reactiveSFESimOfBC n cfg C) A` at any `fuel : ℕ` (including partial fuel below
`ucPullBridgeFuel`), combining `fReactiveSFE_polyBounded` (`0` calls) with
`reactiveSFESimOfBC_isBounded`. -/
theorem isQueryBounded_run_fReactiveSFE_compSim_ofBC_typedPush (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveSFEOfBCNetQ n) (ReactiveSFEOfBCNetR n) AdvQ AdvR)
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    {κ tA tZ : ℕ} {z : List Bool} (hA : (A κ Cset).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfBC n cfg C) A) Cset Z κ) z fuel).IsQueryBounded
      (ucCompSimBound (reactiveSFESimOfBCCallBudget n Cset) tA +
        fuel * max tZ (ucCompSimBound (reactiveSFESimOfBCCallBudget n Cset) tA)) := by
  have hF : ((fReactiveSFE n cfg F).toProtocol κ Cset).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using fReactiveSFE_polyBounded n cfg F κ Cset
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem hF
    (hA.comp (reactiveSFESimOfBC_isBounded n cfg C κ Cset)) hZ fuel

end BudgetProofs

/-! ### 2. Budget tightness and single-query ideal-side fuel-gap sharpness -/

section Sharpness

private theorem reactiveSFESim_runFrom_query_bind {n : ℕ} {α : Type} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (AuthGMWSim.IdealNetSpec n) α) (s : DenseAuthState n) :
    (reactiveSFESim n cfg C κ Cset).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) s =
      reactiveSFESimHandle n cfg C κ Cset (.inr (.inr q)) s >>= fun p =>
        (reactiveSFESim n cfg C κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2 :=
  rfl

private theorem reactiveSFESim_poll_back_eq (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 1 cfg) (κ : ℕ) (hM : 0 < reactiveSFECap 1 cfg C κ)
    (bq : AuthGMWBackQ 1)
    (hbq : bq = .queryWire 0 (.gate (.const false)) ∨ bq = .queryOpen 0 0)
    (sD : DenseAuthState 1) :
    ∃ f : ReactiveSFEIdealR 1 → ReactiveSFERealR 1 × DenseAuthState 1,
      ((reactiveSFESim 1 cfg C κ ∅).handle (.inr (.inr (.inr bq)))).run sD =
        queryNet (NetR := ReactiveSFEIdealR 1) (.inr (.query 0)) >>= fun r => pure (f r) := by
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  refine ⟨fun rep =>
    let M := reactiveSFECap 1 cfg C κ
    let sub : Fin 1 → Bool := match rep with
      | .inr (.status st) => st.submitted
      | _ => fun _ => false
    let res := (reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code ∅ sub 0 0
      (sD.normalizeCap M)).stepBackdoor M bq
    (.inr (.inr (.inr res.1)), res.2), ?_⟩
  rcases hbq with rfl | rfl <;>
    simp only [reactiveSFESim, reactiveSFESimHandle, StateT.run, hne, ↓reduceIte,
      reactiveSFESimBack, reactiveSFEBackQWire?, hM, Nat.zero_div, reactiveSFEPollSubmitted,
      bind_assoc] <;>
    refine bind_congr fun rep => ?_ <;>
    rcases rep with _ | (_ | _) <;>
    simp only [pure_bind, reactiveSFESimBackPost, Nat.zero_div]

private theorem handle_startOpen_one_pre (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 1 cfg) (κ : ℕ) (hM : 0 < reactiveSFECap 1 cfg C κ)
    (sR : AuthGMWBCRelay.Relay1State) (hv : (sR.base.view 0).get (.openReady 0 0 0) = none)
    (sA : AuthGMWSimWordState 1) (sD : DenseAuthState 1) :
    let q0 : RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1) :=
      .inr (.inr (.inr (.outer (.step (.startOpen 0 0 0)))))
    let qI : ReactiveSFEIdealQ 1 := .inr (.query 0)
    ∃ (st₂ : ReactiveSFEIdealR 1 → ReactiveSFEIdealR 1 → DenseAuthState 1)
      (wrap : ReactiveSFEIdealR 1 → ReactiveSFEIdealR 1 →
        AuthGMWSimWordState 1 × DenseAuthState 1 →
        RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1) ×
          (reactiveSFESimOfBC 1 cfg C κ ∅).State),
      ((reactiveSFESimOfBC 1 cfg C κ ∅).handle q0).run ((sR, sA), sD) =
        queryNet qI >>= fun r₁ => queryNet qI >>= fun r₂ =>
          wrap r₁ r₂ <$> (reactiveSFESim 1 cfg C κ ∅).runFrom (liftSubNet
            (AuthGMWSimWordState.simStartOpenWord κ (reactiveSFECap 1 cfg C κ) ∅ 0 0 0 sA))
            (st₂ r₁ r₂) := by
  choose f1 hf1 using fun st =>
    reactiveSFESim_poll_back_eq cfg C κ hM (.queryWire 0 (.gate (.const false))) (.inl rfl) st
  choose f2 hf2 using fun st =>
    reactiveSFESim_poll_back_eq cfg C κ hM (.queryOpen 0 0) (.inr rfl) st
  let cap := reactiveSFECap 1 cfg C
  let mkR (a₁ a₂ : RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) : AuthGMWBCRelay.Relay1State :=
    let rw0 := match a₁ with | .inr r => r | _ => .ack
    let ro0 := match a₂ with | .inr r => r | _ => .ack
    { sR with base := (if sR.zeroInit && AuthGMWBCRelay.backWireDefined rw0 &&
        AuthGMWBCRelay.backOpenVoted ro0 then some true else none).elim sR.base fun b =>
          AuthGMWBCRelay.emit κ (cap κ) (.openReady 0 0 0) b sR.base }
  refine ⟨fun r₁ r₂ => (f2 (f1 sD r₁).2 r₂).2, fun r₁ r₂ y =>
    (.inr (.inr (.inr (.inl .ack))),
      ((mkR (subReply (f1 sD r₁).1) (subReply (f2 (f1 sD r₁).2 r₂).1), y.1), y.2)), ?_⟩
  let S1 := authGMWSimWordOfBC 1 cap
  let gR : AuthGMWBCRealR 1 → RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1) :=
    fun r => .inr (.inr r)
  let S := reactiveSFESim 1 cfg C κ ∅
  have hsm : (gR <$> (S1 κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run (sR, sA) =
      (fun p => (gR p.1, p.2)) <$>
        ((S1 κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run (sR, sA) :=
    StateT.run_map ..
  change Equiv.prodAssoc _ _ _ <$> S.runFrom
    (liftSubNet ((gR <$> (S1 κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run
      (sR, sA))) sD = _
  rw [hsm, authGMWSimWordOfBC_one_startOpen cap hM sR hv sA]
  refine (congrArg (_ <$> ·) ((runFrom_liftSubNet_map S _ _ sD).trans (congrArg (_ <$> ·)
    (reactiveSFESim_runFrom_query_bind cfg C κ ∅ _ _ sD)))).trans ?_
  rw [Functor.map_map, map_bind]
  refine ((congrArg (· >>= _) (hf1 sD)).trans (bind_assoc _ _ _)).trans ?_
  refine bind_congr fun r₁ => (pure_bind _ _).trans ?_
  refine ((congrArg (_ <$> ·) (reactiveSFESim_runFrom_query_bind cfg C κ ∅ _ _ _)).trans
    (map_bind _ _ _)).trans ?_
  refine ((congrArg (· >>= _) (hf2 (f1 sD r₁).2)).trans (bind_assoc _ _ _)).trans ?_
  refine bind_congr fun r₂ => (pure_bind _ _).trans ?_
  exact (congrArg (_ <$> ·) (runFrom_liftSubNet_map S _ _ _)).trans (Functor.map_map _ _ _)

/-- Exactness of `reactiveSFESimOfBCExtBudget 1 ∅ = 3` for the all-state
`Machine.IsExtQueryBounded` predicate whenever `0 < cfg.maxRounds κ`: from a state with
`zeroCommitted = true` and wire `0` marked ready, `startOpen 0 0 0` triggers `3` ideal queries
(`relay1OpenReady`'s two backdoor peeks plus `simStartOpenWord`'s `queryOpen`). -/
theorem not_isExtQueryBounded_two_reactiveSFESimOfBC_one (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 1 cfg) (κ : ℕ) (hR : 0 < cfg.maxRounds κ) :
    ¬ (reactiveSFESimOfBC 1 cfg C κ ∅).IsExtQueryBounded 2 := by
  intro hb
  let M := reactiveSFECap 1 cfg C κ
  have hM : 0 < reactiveSFECap 1 cfg C κ := Nat.mul_pos hR (reactiveSFECodeStride_pos 1 _ _ _)
  let bc0 : MultiBCState 1 :=
    MultiBCState.init (authGMWBCCap 1 (reactiveSFECap 1 cfg C) κ) (multiBCBitMsgCap κ) ∅
  let sR : AuthGMWBCRelay.Relay1State := { base := { bc := bc0 } }
  let sA : AuthGMWSimWordState 1 :=
    { AuthGMWSimWordState.init 1 κ M ∅ with
      st := { party := fun _ => { wire := { zeroCommitted := true, ready := [0] } } } }
  obtain ⟨st₂, wrap, hpre⟩ := handle_startOpen_one_pre cfg C κ hM sR rfl sA
    (DenseAuthState.empty M false)
  have h2 := hb (.inr (.inr (.inr (.outer (.step (.startOpen 0 0 0))))))
    ((sR, sA), DenseAuthState.empty M false)
  rw [hpre] at h2
  have h0 := (OracleComp.isCostBounded_map_iff _ _ _).mp
    ((OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.IsCostBounded.liftBind_iff.mp h2).2 (.inr .ack))).2 (.inr .ack))
  obtain ⟨f3, hf3⟩ := reactiveSFESim_poll_back_eq cfg C κ hM (.queryOpen 0 0) (.inr rfl)
    (st₂ (.inr .ack) (.inr .ack))
  simp only [AuthGMWSimWordState.simStartOpenWord, Finset.notMem_empty, ↓reduceIte,
    decide_eq_true hM, Bool.true_and, show (!(sA.st.party 0).openSt.aborted &&
      (sA.st.party 0).wire.ready.contains 0 && (sA.st.party 0).wire.zeroCommitted &&
      !(sA.st.party 0).openSt.openStarted.contains (0, 0)) = true from rfl,
    AuthGMWSim.qIdealBack, bind_assoc] at h0
  have h0' := (reactiveSFESim_runFrom_query_bind cfg C κ ∅
    (.inr (.queryOpen 0 0)) _ (st₂ (.inr .ack) (.inr .ack))) ▸ h0
  dsimp only [reactiveSFESim, StateT.run] at hf3
  rw [hf3] at h0'
  have hbad := (OracleComp.IsCostBounded.liftBind_iff.mp
    (Eq.mp (congrArg (fun p => OracleComp.IsCostBounded _ p _) (bind_assoc _ _ _)) h0')).1
  simp only [Sum.elim_inr] at hbad
  omega

/-- Construction-specific ideal-side fuel-gap sharpness at `n = 1, Cset = ∅` (reusing
`TypedPush.pushProbeEnv` and `eval_run_typedPush_pushProbeEnv_five`; scheduler timeout, not a
protocol attack, valid for every `F` without `hCeval`): whenever `0 < cfg.maxRounds κ`, on a single
`startOpen 0 0 0` query from the idle initial state, the ideal run under `reactiveSFESimOfBC` times
out below `7 = ucPullBridgeFuel 1 2` and completes at `7` (while the real run completes at
`5 = ucPullBridgeFuel 1 1`), yielding `Game.advantage = 1` whenever `5 ≤ fuelR` and `fuelI < 7`
(including equal fuels `5` and `6`). Thus the ideal factor cannot drop to `1`;
`9 = ucPullBridgeFuel 1 3` remains sufficient from the idle state because the third query of
`not_isExtQueryBounded_two_reactiveSFESimOfBC_one` requires `zeroCommitted = true` and
`0 ∈ ready`. -/
theorem reactiveSFEOfBC_one_startOpen_ideal_fuel_sharpness (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily 1 cfg) (F : ℕ × List Bool → List Bool) (κ : ℕ)
    (hR : 0 < cfg.maxRounds κ) (z : List Bool) :
    let q : RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1) :=
      .inr (.inr (.inr (.outer (.step (.startOpen 0 0 0)))))
    let SR := ucTypedPushSystem (reactiveSFEProtocolOfBC 1 cfg C) (dummyAdversary 1 _ _) ∅
      (pushProbeEnv q) κ
    let SI := ucTypedPushSystem (fReactiveSFE 1 cfg F).toProtocol (reactiveSFESimOfBC 1 cfg C) ∅
      (pushProbeEnv q) κ
    (∀ fuelI < 7, (TypedPush.run SI z fuelI).eval = PMF.pure none) ∧
      (∀ fuelI ≥ 7, (TypedPush.run SI z fuelI).eval = PMF.pure (some true)) ∧
      (∀ fuelR ≥ 5, ∀ fuelI < 7,
        Game.advantage (TypedPush.exec SR z fuelR).eval (TypedPush.exec SI z fuelI).eval = 1) := by
  intro q SR SI
  let M := reactiveSFECap 1 cfg C κ
  have hM : 0 < reactiveSFECap 1 cfg C κ := Nat.mul_pos hR (reactiveSFECodeStride_pos 1 _ _ _)
  let bc0 : MultiBCState 1 :=
    MultiBCState.init (authGMWBCCap 1 (reactiveSFECap 1 cfg C) κ) (multiBCBitMsgCap κ) ∅
  let sR : AuthGMWBCRelay.Relay1State := { base := { bc := bc0 } }
  let sA := AuthGMWSimWordState.init 1 κ M ∅
  let sD : DenseAuthState 1 := DenseAuthState.empty M false
  obtain ⟨st₂, wrap, hpre⟩ := handle_startOpen_one_pre cfg C κ hM sR rfl sA sD
  have hinit : ((reactiveSFESimOfBC 1 cfg C κ ∅).init).eval = PMF.pure ((sR, sA), sD) := by
    have h1 : (authGMWSimWordOfBC 1 (reactiveSFECap 1 cfg C) κ ∅).init = pure (sR, sA) := rfl
    simp only [reactiveSFESimOfBC, compSim, Machine.comp, hybridSim, hybridSimMachine, h1,
      reactiveSFESim, Finset.not_nonempty_empty, decide_false, sD, M]
    rfl
  obtain ⟨hlo, hhi, hadv⟩ := eval_run_typedPush_pushProbeEnv_two_ext_threshold
    (reactiveSFEProtocolOfBC 1 cfg C) (fReactiveSFE 1 cfg F).toProtocol
    (reactiveSFESimOfBC 1 cfg C) ∅ q κ z fun s0 hs0 sP _ => by
    have hs0' : s0 = ((sR, sA), sD) := (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs0)
    subst hs0'
    have hadv0 : ((reactiveSFESimOfBC 1 cfg C κ ∅).handle q).run ((sR, sA), sD) =
        queryNet (.inr (.query 0)) >>= fun r₁ => queryNet (.inr (.query 0)) >>= fun r₂ =>
          pure (wrap r₁ r₂ (sA, st₂ r₁ r₂)) := by
      rw [hpre]
      simp only [AuthGMWSimWordState.simStartOpenWord, Finset.notMem_empty, ↓reduceIte,
        show (sA.st.party 0).wire.zeroCommitted = false from rfl, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, liftSubNet, OracleComp.interpret_pure]
      rfl
    exact ⟨.inr (.query 0), _, _, fun _ => .inr (.query 0), _, _, _, hadv0, rfl, rfl⟩
  refine ⟨fun f hf => hlo f (Nat.lt_succ_iff.mp hf), hhi, fun fR hfR fI hfI => ?_⟩
  rw [hadv fR fI, ite_eq_right (by omega)]

/-- Full-corruption (`Cset = Finset.univ`) reversed fuel-gap sharpness for all `n : ℕ` (including
`n = 0`), reusing `pushProbeEnv` and `eval_run_typedPush_pushProbeEnv_zero_ext_threshold` (scheduler
timeout, not a protocol attack, valid for every `F` without `hCeval`): because
`reactiveSFESimOfBCExtBudget n Finset.univ = 0`, the ideal run on `pushProbeEnv q` finishes at
exact fuel `3 = ucPullBridgeFuel 1 0` (timing out for all `fuelI < 3`), giving `Game.advantage = 1`
whenever `fuelR < 5` and `3 ≤ fuelI` (including equal fuels `3` and `4`). -/
theorem reactiveSFEOfBC_univ_ideal_fuel_sharpness (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (F : ℕ × List Bool → List Bool)
    (q : RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n)) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (reactiveSFEProtocolOfBC n cfg C) (dummyAdversary n _ _)
      Finset.univ (pushProbeEnv q) κ
    let SI := ucTypedPushSystem (fReactiveSFE n cfg F).toProtocol (reactiveSFESimOfBC n cfg C)
      Finset.univ (pushProbeEnv q) κ
    (∀ fuelI < 3, (TypedPush.run SI z fuelI).eval = PMF.pure none) ∧
      (∀ fuelI ≥ 3, (TypedPush.run SI z fuelI).eval = PMF.pure (some true)) ∧
      (∀ fuelR < 5, ∀ fuelI ≥ 3,
        Game.advantage (TypedPush.exec SR z fuelR).eval (TypedPush.exec SI z fuelI).eval = 1) := by
  obtain ⟨hlo, hhi, hadv⟩ := eval_run_typedPush_pushProbeEnv_zero_ext_threshold
    (reactiveSFEProtocolOfBC n cfg C) (fReactiveSFE n cfg F).toProtocol
    (reactiveSFESimOfBC n cfg C) Finset.univ q κ z (fun q' s' => by
      simpa only [reactiveSFESimOfBCExtBudget, ↓reduceIte] using
        reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Finset.univ q' s')
  exact ⟨fun f hf => hlo f (Nat.lt_succ_iff.mp hf), hhi,
    fun fR hfR fI hfI => by rw [hadv fR fI hfI, ite_eq_left (Nat.lt_succ_iff.mp hfR)]⟩

end Sharpness

/-! ### 3. Single-party 2-round stateful latch environment and its query/cost budgets -/

/-- Two-round, 1-bit-state/input/output parameters for the single-party reactive latch witness. -/
@[expose] def reactiveSFEOfBCLatch1Cfg : ReactiveSFEParams :=
  ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- Zero-gate single-party stateful 1-bit latch circuit `(st, x) ↦ (x, st)` storing each round's
input bit in the unopened hidden state and outputting the prior round's state bit. -/
@[expose] def reactiveSFEOfBCLatch1Circuit : ReactiveSFECircuitFamily 1 reactiveSFEOfBCLatch1Cfg :=
  fun _ => { size := 0, program := .empty, outputs := fun
    | ⟨0, _⟩ => .input ⟨1, Nat.one_lt_two⟩
    | ⟨1, _⟩ => .input ⟨0, Nat.zero_lt_two⟩ }

/-- Honest 47-query (4 party queries, 43 adversary scheduling queries, 0 private coins) environment
driving `reactiveSFEProtocolOfBC 1 reactiveSFEOfBCLatch1Cfg reactiveSFEOfBCLatch1Circuit` across
both rounds with inputs `[b₀]` and `[b₁]`, accepting iff round `0` outputs `[false]` and round `1`
outputs `[b₀]`. -/
@[expose] def reactiveSFEOfBCLatch1Env (b₀ b₁ : Bool) :
    Environment 1 ReactiveSFEInput (SFEOutput (List Bool))
      (RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1)) :=
  let code := (reactiveSFEOfBCLatch1Circuit 0).code
  let sched (r : ℕ) : List (AuthGMWNetQ 1) :=
    (reactiveSFERoundWireSpec 1 1 1 code r).flatMap (fun
      | (w, .input owner) =>
        [.startWire 0 w (.input owner), .finishInputShare 0 w, .finalizeWire w (.input owner)]
      | (w, .gate g) => [.startWire 0 w (.gate g), .finalizeWire w (.gate g)]) ++
    (reactiveSFERoundOpenWires 1 1 1 code r 0).flatMap fun w =>
      [.startOpen 0 w 0, .finalizeOpen w 0]
  let send (qs : List (AuthGMWNetQ 1))
      (k : ProbOracleComp (execSpec 1 ReactiveSFEInput (SFEOutput (List Bool))
        (RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1))
        (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1))) Bool) :=
    qs.foldr (fun q acc => queryAdv (.inr (.inr (.inr (.outer (.step q))))) >>= fun _ => acc) k
  fun _ _ =>
    queryParty 0 (.input 0 [b₀]) >>= fun _ =>
      send (.initZero 0 :: sched 0) (queryParty 0 (.query 0) >>= fun r₀ =>
        queryParty 0 (.input 1 [b₁]) >>= fun _ =>
          send (sched 1) (queryParty 0 (.query 1) >>= fun r₁ =>
            pure (match r₀, r₁ with
              | some (.output v₀), some (.output v₁) => decide (v₀ = [false] ∧ v₁ = [b₀])
              | _, _ => false)))

/-- Weighted per-query cost bound for `reactiveSFEOfBCLatch1Env b₀ b₁` (`4` party queries, `43`
adversary scheduling queries, `0` private coin draws; coin cost is unconstrained). -/
theorem isCostBounded_reactiveSFEOfBCLatch1Env (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool)
    (cP cA : ℕ)
    (cost : ℕ ⊕ ((Fin 1 × ReactiveSFEInput) ⊕
      RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1)) → ℕ)
    (hP : ∀ p, cost (.inr (.inl p)) ≤ cP) (hA : ∀ q, cost (.inr (.inr q)) ≤ cA) :
    (reactiveSFEOfBCLatch1Env b₀ b₁ κ z).IsCostBounded cost (4 * cP + 43 * cA) := by
  let S := execSpec 1 ReactiveSFEInput (SFEOutput (List Bool))
    (RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1))
    (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1))
  have hsend (qs : List (AuthGMWNetQ 1)) (len : ℕ) (hlen : qs.length = len)
      {k : ProbOracleComp S Bool} {m : ℕ} (hk : k.IsCostBounded cost m) :
      (qs.foldr (fun q acc => queryAdv (.inr (.inr (.inr (.outer (.step q))))) >>= fun _ => acc)
        k).IsCostBounded cost (len * cA + m) := by
    subst hlen
    induction qs with
    | nil => simpa only [List.foldr_nil, List.length_nil, Nat.zero_mul, Nat.zero_add]
    | cons _ qs ih =>
      refine (((OracleComp.IsCostBounded.query (Sum.inr (.inr _))).mono (hA _)).bind
        fun _ => ih).mono ?_
      simp only [List.length_cons, Nat.succ_mul]
      omega
  have hqp {x : ReactiveSFEInput} {k : Option (SFEOutput (List Bool)) → ProbOracleComp S Bool}
      {m : ℕ} (hk : ∀ r, (k r).IsCostBounded cost m) :
      (queryParty 0 x >>= k).IsCostBounded cost (cP + m) :=
    ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (0, x)))).mono (hP _)).bind hk
  exact (hqp fun _ => hsend _ 22 (by decide) (hqp fun _ => hqp fun _ =>
    hsend _ 21 (by decide) (hqp fun _ => .pure _ 0))).mono (by omega)

/-- `reactiveSFEOfBCLatch1Env b₀ b₁` makes at most `47` total calls (4 party queries, 43 adversary
scheduling queries, 0 private coin draws) at every `κ` and `z`. -/
theorem isQueryBounded_reactiveSFEOfBCLatch1Env (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (reactiveSFEOfBCLatch1Env b₀ b₁ κ z) 47 :=
  isCostBounded_reactiveSFEOfBCLatch1Env b₀ b₁ κ z 1 1 (fun _ => 1)
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- Every execution path of `reactiveSFEOfBCLatch1Env b₀ b₁` takes at least `180` dummy-adversary
scheduler steps (`4 * 2 + 43 * 4`) before halting, so `ucTypedPushSystem` needs fuel `≥ 181`. -/
theorem hasMinDummySteps_reactiveSFEOfBCLatch1Env (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    HasMinDummySteps (reactiveSFEOfBCLatch1Env b₀ b₁ κ z) 180 := by
  let S := execSpec 1 ReactiveSFEInput (SFEOutput (List Bool))
    (RoutedNetQ 1 ReactiveSFEInput (ReactiveSFEOfBCNetQ 1))
    (RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1))
  let send (qs : List (AuthGMWNetQ 1)) (k : ProbOracleComp S Bool) :=
    qs.foldr (fun q acc => queryAdv (.inr (.inr (.inr (.outer (.step q))))) >>= fun _ => acc) k
  have hms (qs : List (AuthGMWNetQ 1)) (k : ProbOracleComp S Bool) (m tot : ℕ)
      (htot : 4 * qs.length + m = tot) (hk : HasMinDummySteps k m) :
      HasMinDummySteps (send qs k) tot := by
    subst htot
    induction qs with
    | nil => simpa only [send, List.foldr_nil, List.length_nil, Nat.mul_zero, Nat.zero_add]
    | cons _ qs ih =>
      intro _
      change HasMinDummySteps (send qs k) (4 * (qs.length + 1) + m - 4)
      rwa [show 4 * (qs.length + 1) + m - 4 = 4 * qs.length + m by omega]
  exact fun _ => hms _ _ 90 178 (by decide) fun _ _ =>
    hms _ _ 2 86 (by decide) fun _ => rfl

-- Concrete budget values across all branches (n = 0, n = 1, and Cset = Finset.univ).
private example :
    reactiveSFESimOfBCExtBudget 0 ∅ = 0 ∧ reactiveSFESimOfBCExtBudget 1 ∅ = 3 ∧
      reactiveSFESimOfBCExtBudget 3 ∅ = 2 ∧
      reactiveSFESimOfBCExtBudget 3 ({1, 2} : Finset (Fin 3)) = 3 ∧
      reactiveSFESimOfBCExtBudget 4 ({0, 1, 2} : Finset (Fin 4)) = 4 ∧
      reactiveSFESimOfBCCallBudget 1 Finset.univ = 0 ∧
      reactiveSFESimOfBCCallBudget 2 Finset.univ = 1 := by
  decide

end Cslib.Crypto.Protocols.UC

end
