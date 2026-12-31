/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBC
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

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

In `Cslib.Crypto.Protocols.UC`:

* `authGMWSimWordOfBCExtBudget`, `reactiveSFESimOfBCExtBudget`, `reactiveSFESimOfBCCallBudget`.
* `reactiveSFEOfBCLatch1Cfg`, `reactiveSFEOfBCLatch1Circuit`, `reactiveSFEOfBCLatch1Env`:
  single-party 2-round stateful 1-bit latch parameters, circuit, and 47-query honest environment.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `reactiveSFEProtocolOfBC_isBounded`, `authGMWSimWordOfBC_isExtQueryBounded`,
  `reactiveSFESimOfBC_isExtQueryBounded`, `reactiveSFESimOfBC_isBounded`,
  `isQueryBounded_run_fReactiveSFE_compSim_ofBC_typedPush`.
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

/-- Sufficient per-activation external-query budget of `authGMWSimWordOfBC n cap κ Cset`
(constant in `κ` and independent of `cap`). -/
@[expose] def authGMWSimWordOfBCExtBudget (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if n = 1 then 3
  else if Cset = ∅ then 1
  else Cset.card + 2

/-- Per-activation external-query budget of `reactiveSFESimOfBC n cfg C κ Cset` (constant in `κ`
and independent of `cfg` and `C`; exact at `Cset = Finset.univ` and at `n = 1, Cset = ∅` when
`0 < cfg.maxRounds κ`, sufficient for `n ≥ 2` and `Cset ≠ Finset.univ`). -/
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

open AuthGMWSimWordState (QueryWeights)

private abbrev coinCost {ι : Type} (coin : ℕ) (w : ι → ℕ) : ℕ ⊕ ι → ℕ :=
  Sum.elim (fun _ => coin) w

private def bcCap (wt : QueryWeights) (n : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then (if 2 ≤ n then wt.coin else 0)
  else if n = 1 then max (3 * wt.backQuery) (max wt.coin (max wt.deliverOpen wt.deliverWire))
  else if Cset = ∅ then
    max (2 * wt.coin) (max (wt.backQuery + wt.coin) (max wt.deliverOpen wt.deliverWire))
  else max (2 * wt.coin) (max (wt.backQuery + wt.coin)
    (max (Cset.card * wt.vote + wt.deliverOpen + wt.partyQueryOpen)
      (max (Cset.card * wt.vote + wt.deliverWire) wt.abort)))

private theorem real_le_bcCap {n : ℕ} (wt : QueryWeights) (Cset : Finset (Fin n))
    (q : AuthGMWRealQ n) : wt.real Cset q ≤ bcCap wt n Cset := by
  rcases q with _ | (nq | ⟨j, _⟩)
  · exact Nat.zero_le _
  · by_cases hu : Cset = Finset.univ
    · subst hu
      cases nq <;> simp [QueryWeights.real, bcCap]
    · by_cases h1 : n = 1
      · subst h1
        have he : Cset = ∅ := (corruptSet_empty_or_univ_of_le_one le_rfl Cset).resolve_right hu
        subst he
        cases nq <;> simp only [QueryWeights.real, bcCap, hu, Finset.notMem_empty,
          Finset.card_empty, Nat.zero_mul, Nat.zero_add, or_true, ↓reduceIte] <;> omega
      · by_cases he : Cset = ∅
        · subst he
          cases nq <;> simp [QueryWeights.real, bcCap, hu, h1]
        · cases nq <;> simp only [QueryWeights.real, bcCap, hu, h1, he, ↓reduceIte,
            false_or] <;> (try split_ifs) <;> omega
  · dsimp only [QueryWeights.real]
    refine Fin.cases (Nat.zero_le _) (fun e => ?_) j
    have hn : 2 ≤ n := by
      match n with
      | 0 | 1 => exact Fin.elim0 e
      | _ + 2 => omega
    simp only [bcCap, Fin.cases_succ, hn, ↓reduceIte]
    split_ifs <;> omega

private theorem cost_authGMWSimWordOfBC_one (wt : QueryWeights) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin 1)) (q : AuthGMWBCRealQ 1)
    (s : (authGMWSimWordOfBC 1 cap κ Cset).State) :
    (((authGMWSimWordOfBC 1 cap κ Cset).handle q).run s).IsCostBounded
      (coinCost wt.coin wt.ideal) (bcCap wt 1 Cset) := by
  let cP := Sum.elim (wt.ideal (n := 1)) (wt.real Cset)
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (cJ := cP) (fun pq st => ?_) ?_ s.2)
  · rcases pq with iq | rq
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr iq))
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (wt.isCostBounded_authGMWSimWord cap κ Cset rq st)
  · have hsim (rq : AuthGMWCompNetQ 1) : (AuthGMWBCRelay.relay1SimCall rq).IsCostBounded
        (coinCost wt.coin cP) (wt.real Cset (.inr rq)) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr rq))))
    have hbk (bq : AuthGMWBackQ 1) : (AuthGMWBCRelay.relay1BackCall bq).IsCostBounded
        (coinCost wt.coin cP) (wt.ideal (.inr bq)) :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (Sum.inr bq))))
    rcases q with _ | ((nq | ⟨_, _⟩) | ⟨j, sq⟩)
    · exact .pure _ _
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [AuthGMWBCRelay.relay1Outer]
      cases nq.bcKey with
      | none =>
        cases AuthGMWBCRelay.privateRead? nq with
        | some _ => exact .pure _ _
        | none => exact (hsim (.outer nq)).bind_pure.mono (real_le_bcCap wt Cset _)
      | some key =>
        dsimp only
        split_ifs with hg <;> try exact .pure _ _
        rcases key with _ | _ | ⟨_, w, _⟩ <;> try exact .pure _ _
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [AuthGMWBCRelay.relay1OpenReady]
        cases (s.1.base.view 0).get (.openReady 0 w 0) with
        | some _ => exact .pure _ _
        | none =>
          have hu : Cset ≠ Finset.univ := fun h => hg.1 (h ▸ Finset.mem_univ _)
          refine ((hbk _).bind fun _ => (hbk _).bind fun _ => (hsim _).bind_pure).mono ?_
          simp only [QueryWeights.ideal, QueryWeights.real, bcCap, hu, ↓reduceIte]
          split_ifs <;> omega
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
    · refine Fin.cases (fun _ => .pure _ _) (fun j' sq' => ?_) j sq
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hsim (.sub j' sq'))).mono
        (real_le_bcCap wt Cset _)

private theorem cost_authGMWSimWordOfBC_ne_one {n : ℕ} (hn : n ≠ 1) (wt : QueryWeights)
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n)
    (s : (compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).State) :
    (((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle q).run s).IsCostBounded
      (coinCost wt.coin wt.ideal) (bcCap wt n Cset) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (wt.isCostBounded_authGMWSimWord cap κ Cset) ?_ s.2)
  have hcall (rq : AuthGMWCompNetQ n) : (AuthGMWBCRelay.relayCall rq).IsCostBounded
      (coinCost wt.coin (wt.real Cset)) (wt.real Cset (.inr rq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr rq)))
  have hle (rq : AuthGMWCompNetQ n) := real_le_bcCap wt Cset (.inr rq)
  rcases q with _ | ((nq | ⟨_, _⟩) | ⟨j, sq⟩)
  · exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [AuthGMWBCRelay.relayOuter]
    cases nq.bcKey with
    | none =>
      dsimp only [AuthGMWBCRelay.relayPrivate]
      cases hpr : AuthGMWBCRelay.privateRead? nq with
      | none => exact (hcall (.outer nq)).bind_pure.mono (hle _)
      | some pr =>
        rcases pr with sk | ⟨_, w, r⟩
        · dsimp only
          split_ifs <;> try exact .pure _ _
          cases (s.1.view sk.verifier).syncChallenge.lookup sk <;>
            cases (s.1.view sk.verifier).syncResponse.lookup sk <;> try exact .pure _ _
          have hnq : nq = .syncVerify sk := by
            cases nq <;> cases hpr
            rfl
          subst hnq
          exact ((hcall _).bind fun _ => (hcall _).bind_pure).mono (by
            simpa only [QueryWeights.real, Nat.add_zero] using
              hle (.outer (.syncRespond sk false)))
        · dsimp only
          split_ifs <;> try exact .pure _ _
          have hsp : (AuthGMWBCRelay.relaySyncPeers Cset fun j =>
              .startOpen j w r).IsCostBounded (coinCost wt.coin (wt.real Cset)) 0 := by
            simpa only [Nat.mul_zero, AuthGMWBCRelay.relaySyncPeers] using
              isCostBounded_foldlM_corrupt Cset 0 _ fun j hj =>
                (hcall (.outer (.startOpen j w r))).bind_pure.mono (by simp [QueryWeights.real, hj])
          exact (hsp.bind fun _ => (hcall (.outer nq)).bind_pure).mono
            (by simpa only [Nat.zero_add] using hle _)
    | some key =>
      dsimp only
      split_ifs with hg <;> try exact .pure _ _
      have hu : Cset ≠ Finset.univ := fun h => hg.1 (h ▸ Finset.mem_univ _)
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      dsimp only [AuthGMWBCRelay.relayEstablish]
      cases (s.1.view key.sender).get key <;> dsimp only <;> try exact .pure _ _
      split_ifs <;> try exact .pure _ _
      rcases key with _ | _ | ⟨i, _, r⟩ <;> dsimp only
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono (hle _)
      · refine ((hcall _).bind fun _ =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono ?_
        simp only [QueryWeights.real, bcCap, hu, hn, ↓reduceIte]
        split_ifs <;> omega
      · cases AuthGMWBCRelay.openProbe? i r <;> try exact .pure _ _
        refine ((hcall _).bind fun _ => (hcall _).bind_pure).mono ?_
        simp only [QueryWeights.real, bcCap, hu, hn, ↓reduceIte, Fin.cases_succ]
        split_ifs <;> omega
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · refine Fin.cases (fun _ => .pure _ _) (fun j' sq' => ?_) j sq
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall (.sub j' sq'))).mono (hle _)

private def rsfeWeights {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) : QueryWeights where
  coin := coin
  vote := 0
  partyQueryOpen := 1
  backQuery := 1
  deliverWire := Cset.card + 1
  deliverOpen := 2
  abort := 1

private def rsfeOuterCost {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) :
    ReactiveSFERealQ n → ℕ
  | .inr (.inr iq) => (rsfeWeights coin Cset).ideal iq
  | _ => 0

private theorem cost_reactiveSFESim {n : ℕ} (coin : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    ((reactiveSFESimHandle n cfg C κ Cset q).run s).IsCostBounded
      (coinCost coin fun _ => 1) (rsfeOuterCost coin Cset q) := by
  let c := coinCost (ι := ReactiveSFEIdealQ n) coin fun _ => 1
  have hq (nq : ReactiveSFEIdealQ n) :
      (queryNet (NetR := ReactiveSFEIdealR n) nq).IsCostBounded c 1 :=
    OracleComp.IsCostBounded.query (Sum.inr nq)
  have hpoll (r : ℕ) : (reactiveSFEPollSubmitted n r).IsCostBounded c 1 :=
    (hq _).bind_zero_right fun rep => by rcases rep with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | (⟨⟩ | (⟨_, x⟩ | bq)) <;>
    dsimp only [reactiveSFESimHandle, StateT.run, rsfeOuterCost, rsfeWeights,
      QueryWeights.ideal] <;>
    try exact .pure _ _
  · split_ifs <;> try exact .pure _ _
    cases x with
    | queryOpen _ =>
      refine OracleComp.IsCostBounded.bind_pure ?_
      dsimp only [reactiveSFECorruptOpenReply]
      split_ifs <;> try exact .pure _ _
      exact (hq _).bind_zero_right fun rep => by
        rcases rep with (_ | (_ | _)) | _ <;> exact .pure _ 0
    | _ => exact .pure _ _
  · split_ifs <;> try exact .pure _ _
    dsimp only [reactiveSFESimBack]
    cases bq <;> dsimp only [reactiveSFEBackQWire?] <;> split_ifs <;> try exact .pure _ _
    · exact (hpoll _).bind_pure
    · exact (hpoll _).bind_pure
    · refine ((hpoll _).bind (m := Cset.card) fun _ => ?_).mono (by omega)
      refine OracleComp.IsCostBounded.bind_pure ?_
      dsimp only [reactiveSFEDeliverWireSync, reactiveSFEFlushCorrupt]
      split_ifs <;> try exact .pure _ _
      simpa only [Nat.mul_one] using
        isCostBounded_foldlM_corrupt Cset 1 _ fun _ _ => (hq _).bind_pure
    · refine (hpoll _).bind (m := 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_
      dsimp only [reactiveSFEDeliverOpenSync]
      split_ifs <;> first | exact (hq _).bind_pure | exact .pure _ _
    · exact (hq _).bind_pure

private theorem cost_reactiveSFESimOfBC (coin n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n ReactiveSFEInput (ReactiveSFEOfBCNetQ n))
    (s : (reactiveSFESimOfBC n cfg C κ Cset).State) :
    (((reactiveSFESimOfBC n cfg C κ Cset).handle q).run s).IsCostBounded
      (coinCost coin fun _ => 1) (bcCap (rsfeWeights coin Cset) n Cset) := by
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (cost_reactiveSFESim coin cfg C κ Cset) ?_ s.2)
  rcases q with p | (⟨⟩ | sq)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p)))).mono (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl ()))))).mono (Nat.zero_le _)
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, liftSubNet]
    refine OracleComp.IsCostBounded.interpret (cost := coinCost coin (rsfeWeights coin Cset).ideal)
      (fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr iq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr iq))))) ?_
    have hsm : ∀ {σ : Type} (x : StateT σ
        (ProbOracleComp (netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
          (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))) (AuthGMWBCRealR n)) (st : σ),
        ((fun r => (Sum.inr (Sum.inr r) :
          RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR n))) <$> x) st =
          (fun p => (Sum.inr (Sum.inr p.1), p.2)) <$> x.run st := fun _ _ => StateT.run_map ..
    rw [hsm, OracleComp.isCostBounded_map_iff]
    clear hsm
    rcases n with _ | _ | m
    · exact cost_authGMWSimWordOfBC_ne_one (by decide) (rsfeWeights coin Cset) _ κ Cset sq s.1
    · exact cost_authGMWSimWordOfBC_one (rsfeWeights coin Cset) _ κ Cset sq s.1
    · exact cost_authGMWSimWordOfBC_ne_one (by omega) (rsfeWeights coin Cset) _ κ Cset sq s.1

/-- Sufficient constant-in-`κ` total-call budget `authGMWBCProtocolBudget n` for
`reactiveSFEProtocolOfBC n cfg C κ Cset` (all `n : ℕ`, independent of `cfg` and `C`; not claimed
minimal). Because `authGMWHybridWordOfBC`'s party handler is pure, `reactiveSFEHybrid`'s party-port
calls incur zero coin draws and do not multiply the budget by `reactiveSFEHybridBudget`. Pass to
`TypedPush.isQueryBounded_run_ucTypedPushSystem` for real-side reachable-run sampling budgets. -/
theorem reactiveSFEProtocolOfBC_isBounded (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveSFEProtocolOfBC n cfg C κ Cset).IsBounded (authGMWBCProtocolBudget n) := by
  let sub := authGMWWordProtocolOfBC n (reactiveSFECap n cfg C) κ Cset
  have hsub : sub.IsBounded (authGMWBCProtocolBudget n) := by
    simpa only [Polynomial.eval_C] using
      authGMWWordProtocolOfBC_polyBounded n (reactiveSFECap n cfg C) κ Cset
  have hrout := isBounded_routeCorrupt Cset hsub
  have h1 : coinCost (ι := Empty) 1 (fun _ => 1) = fun _ => 1 := funext fun | .inl _ => rfl
  have hinit : (reactiveSFEProtocolOfBC n cfg C κ Cset).init.IsQueryBounded
      (authGMWBCProtocolBudget n) := by
    simp only [reactiveSFEProtocolOfBC, compose, Machine.comp, hybridWrap, hybridWrapWith,
      reactiveSFEHybrid, corruptRouter, pure_bind]
    exact hsub.1.bind_pure
  refine ⟨hinit, fun q ⟨sH, sP⟩ => ?_⟩
  let cSub : (Fin n × AuthGMWInput n) ⊕ AuthGMWBCRealQ n → ℕ :=
    Sum.elim (fun _ => 0) (fun _ => authGMWBCProtocolBudget n)
  have hM : ∀ u st, (((corruptRouter Cset sub).handle u).run st).IsCostBounded
      (coinCost 1 fun _ => 1) (cSub u) := fun u st => by
    rw [h1]
    rcases u with ⟨i, x⟩ | rq
    · by_cases hi : i ∈ Cset
      · rw [corruptRouter_handle_inl_of_mem _ _ hi]
        exact .pure _ 0
      · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
        rcases st with ⟨sB, sS⟩
        simp only [sub, authGMWWordProtocolOfBC, composeHetFamily, pkgComposeHetFamily,
          Machine.comp, pkgMultiHybridWrap, authGMWHybridWordOfBC, StateT.run, hi, ↓reduceIte,
          liftHetMultiParty]
        exact .pure _ 0
    · exact hrout.2 (.inr rq) st
  change OracleComp.IsCostBounded (fun _ => 1) _ _
  rw [← h1]
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isCostBounded_runFrom hM ?_ sP)
  rcases q with ⟨_, x⟩ | (⟨⟩ | rq)
  · dsimp only [hybridWrap, hybridWrapWith, StateT.run, liftParty]
    refine (OracleComp.IsCostBounded.interpret (cost := coinCost 1 fun _ => 0) (fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr p => OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p))) ?_).mono (Nat.zero_le _)
    cases x <;> dsimp only [reactiveSFEHybrid, reactiveSFEHybridHandle, StateT.run] <;>
      split_ifs <;> try exact .pure _ 0
    all_goals
      simpa only [Nat.mul_zero] using (OracleComp.IsCostBounded.mapM (n := 0) fun _ _ =>
        OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_run_lift_map sH).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr rq)))

/-- Every activation of `authGMWSimWordOfBC n cap κ Cset` makes at most
`authGMWSimWordOfBCExtBudget n Cset` external ideal-network queries (all `n : ℕ`, `cap`, `κ`,
`Cset`). -/
theorem authGMWSimWordOfBC_isExtQueryBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) :
    (authGMWSimWordOfBC n cap κ Cset).IsExtQueryBounded (authGMWSimWordOfBCExtBudget n Cset) := by
  intro q s
  let wt : QueryWeights := ⟨0, 1, 1, 1, 1, 1, 1⟩
  have hid : wt.ideal (n := n) = fun _ => 1 := funext fun
    | .inl (_, x) => by cases x <;> rfl
    | .inr bq => by cases bq <;> rfl
  have h : (((authGMWSimWordOfBC n cap κ Cset).handle q).run s).IsCostBounded
      (coinCost wt.coin wt.ideal) (bcCap wt n Cset) :=
    match n with
    | 1 => cost_authGMWSimWordOfBC_one wt cap κ Cset q s
    | 0 => cost_authGMWSimWordOfBC_ne_one (by decide) wt cap κ Cset q s
    | _ + 2 => cost_authGMWSimWordOfBC_ne_one (by omega) wt cap κ Cset q s
  rw [hid] at h
  refine h.mono ?_
  simp only [bcCap, authGMWSimWordOfBCExtBudget, wt, Nat.mul_one, Nat.mul_zero]
  split_ifs <;> omega

/-- Every activation of `reactiveSFESimOfBC n cfg C κ Cset` makes at most
`reactiveSFESimOfBCExtBudget n Cset` external ideal-network queries (all `n : ℕ`, `cfg`, `C`, `κ`,
`Cset`; private coin draws are uncharged). -/
theorem reactiveSFESimOfBC_isExtQueryBounded (n : ℕ) (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveSFESimOfBC n cfg C κ Cset).IsExtQueryBounded (reactiveSFESimOfBCExtBudget n Cset) := by
  intro q s
  have hcard : Cset.card ≤ n := (Finset.card_le_univ Cset).trans_eq (Fintype.card_fin n)
  refine (cost_reactiveSFESimOfBC 0 n cfg C κ Cset q s).mono ?_
  simp only [bcCap, rsfeWeights, reactiveSFESimOfBCExtBudget, Nat.mul_zero]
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
  have h1 : coinCost (ι := ReactiveSFEIdealQ n) 1 (fun _ => 1) = fun _ => 1 :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have h := cost_reactiveSFESimOfBC 1 n cfg C κ Cset q s
  rw [h1] at h
  have hcard : Cset.card ≤ n := (Finset.card_le_univ Cset).trans_eq (Fintype.card_fin n)
  refine h.mono ?_
  simp only [bcCap, rsfeWeights, reactiveSFESimOfBCCallBudget,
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

private theorem rsfe_poll_back_eq (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily 1 cfg)
    (κ : ℕ) (hM : 0 < reactiveSFECap 1 cfg C κ) (bq : AuthGMWBackQ 1)
    (hbq : bq = .queryWire 0 (.gate (.const false)) ∨ bq = .queryOpen 0 0)
    (sD : DenseAuthState 1) :
    ∃ f : ReactiveSFEIdealR 1 → ReactiveSFERealR 1 × DenseAuthState 1,
      ((reactiveSFESim 1 cfg C κ ∅).handle (.inr (.inr (.inr bq)))).run sD =
        queryNet (NetR := ReactiveSFEIdealR 1) (.inr (.query 0)) >>= fun r => pure (f r) := by
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := fun h =>
    Finset.notMem_empty (0 : Fin 1) (h ▸ Finset.mem_univ 0)
  let M := reactiveSFECap 1 cfg C κ
  let f : ReactiveSFEIdealR 1 → ReactiveSFERealR 1 × DenseAuthState 1 := fun rep =>
    let sub : Fin 1 → Bool :=
      match rep with | .inr (.status st) => st.submitted | _ => fun _ => false
    let s₁ := reactiveSFESyncWire M (cfg.wState κ) (cfg.wIn κ) (C κ).code ∅ sub 0 0
      (sD.normalizeCap M)
    let res := s₁.stepBackdoor M bq
    (.inr (.inr (.inr res.1)), res.2)
  refine ⟨f, ?_⟩
  rcases hbq with rfl | rfl <;>
    simp only [reactiveSFESim, reactiveSFESimHandle, StateT.run, hne, ↓reduceIte,
      reactiveSFESimBack, reactiveSFEBackQWire?, hM, Nat.zero_div, reactiveSFEPollSubmitted,
      bind_assoc] <;>
    refine bind_congr fun rep => ?_ <;>
    rcases rep with _ | (_ | _) <;>
    simp only [pure_bind, reactiveSFESimBackPost, Nat.zero_div, f, M]

private theorem runFrom_liftSubNet_query_bind (M : Machine
    (netSpec (ReactiveSFEIdealQ 1) (ReactiveSFEIdealR 1))
    (netSpec (ReactiveSFERealQ 1) (ReactiveSFERealR 1))) {β : Type}
    (q : RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR 1) →
      ProbOracleComp (netSpec (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR 1))) β) (s : M.State) :
    M.runFrom (liftSubNet (queryNet q >>= k)) s =
      (M.handle (.inr (.inr q))).run s >>= fun y =>
        M.runFrom (liftSubNet (k (subReply y.1))) y.2 := by
  refine (congrArg (M.runFrom · s) (OracleComp.interpret_bind _ _ _)).trans ?_
  refine (Machine.runFrom_bind M _ _ s).trans ?_
  have hq : M.runFrom (liftSubNet (queryNet q)) s =
      Prod.map subReply id <$> (M.handle (.inr (.inr q))).run s :=
    (congrArg (M.runFrom · s) (OracleComp.interpret_query _ (Sum.inr q))).trans
      ((Machine.runFrom_map M _ _ s).trans (congrArg (_ <$> ·) (Machine.runFrom_query M _ s)))
  exact (congrArg (· >>= _) hq).trans (bind_map_left _ _ _)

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
    rsfe_poll_back_eq cfg C κ hM (.queryWire 0 (.gate (.const false))) (.inl rfl) st
  choose f2 hf2 using fun st => rsfe_poll_back_eq cfg C κ hM (.queryOpen 0 0) (.inr rfl) st
  let cap := reactiveSFECap 1 cfg C
  let mkR (a₁ a₂ : RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) : AuthGMWBCRelay.Relay1State :=
    let rw0 := match a₁ with | .inr r => r | _ => .ack
    let ro0 := match a₂ with | .inr r => r | _ => .ack
    let o := if sR.zeroInit && AuthGMWBCRelay.backWireDefined rw0 &&
      AuthGMWBCRelay.backOpenVoted ro0 then some true else none
    { sR with base := o.elim sR.base fun b =>
        AuthGMWBCRelay.emit κ (cap κ) (.openReady 0 0 0) b sR.base }
  refine ⟨fun r₁ r₂ => (f2 (f1 sD r₁).2 r₂).2, fun r₁ r₂ y =>
    (.inr (.inr (.inr (.inl .ack))),
      ((mkR (subReply (f1 sD r₁).1) (subReply (f2 (f1 sD r₁).2 r₂).1), y.1), y.2)), ?_⟩
  let S1 := compSim (AuthGMWBCRelay.peekSim (authGMWSimWord 1 cap)) (AuthGMWBCRelay.relayOne cap)
  let pSO := AuthGMWSimWordState.simStartOpenWord κ (cap κ) ∅ 0 0 0 sA
  have hS1 : ((S1 κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run (sR, sA) =
      queryNet (.inr (.queryWire 0 (.gate (.const false)))) >>= fun a₁ =>
        queryNet (.inr (.queryOpen 0 0)) >>= fun a₂ =>
          (fun sA' => (Sum.inr (Sum.inl AuthGMWNetR.ack), (mkR a₁ a₂, sA'))) <$> pSO := by
    dsimp only [S1, compSim, Machine.comp, AuthGMWBCRelay.relayOne, AuthGMWBCRelay.relay1Outer,
      AuthGMWNetQ.bcKey, AuthGMWBCKey.sender, AuthGMWBCKey.valid, StateT.run,
      AuthGMWBCRelay.relay1OpenReady, AuthGMWBCRelay.relay1BackCall,
      AuthGMWBCRelay.relay1SimCall, AuthGMWBCRelay.peekSim, authGMWSimWord,
      AuthGMWSimWordState.handleWord, AuthGMWSimWordState.simNetWord]
    simp only [Finset.notMem_empty, not_false_eq_true, show decide (0 < cap κ) = true from
        decide_eq_true hM, and_self, ↓reduceIte, hv, queryNet, Machine.runFrom_bind,
      Machine.runFrom_map, Machine.runFrom_query, StateT.run, bind_map_left, map_bind,
      bind_pure_comp, Functor.map_map, mkR, pSO]
    refine bind_congr fun a₁ => bind_congr fun a₂ => ?_
    cases a₁ <;> cases a₂ <;> rfl
  let gR : AuthGMWBCRealR 1 → RoutedNetR (SFEOutput (List Bool)) (ReactiveSFEOfBCNetR 1) :=
    fun r => .inr (.inr r)
  let S := reactiveSFESim 1 cfg C κ ∅
  have hsm : (gR <$> (S1 κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run (sR, sA) =
      (fun p => (gR p.1, p.2)) <$>
        ((S1 κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run (sR, sA) :=
    StateT.run_map ..
  have hrm {α β : Type} (f : α → β) (p : ProbOracleComp (netSpec (RoutedNetQ 1 (AuthGMWInput 1)
      (AuthGMWBackQ 1)) (RoutedNetR AuthGMWOutput (AuthGMWBackR 1))) α) (st : S.State) :
      S.runFrom (liftSubNet (f <$> p)) st = Prod.map f id <$> S.runFrom (liftSubNet p) st :=
    (congrArg (S.runFrom · st) (OracleComp.interpret_map _ f p)).trans
      (Machine.runFrom_map S _ _ st)
  change Equiv.prodAssoc _ _ _ <$> S.runFrom
    (liftSubNet ((gR <$> (S1 κ ∅).handle (.inr (.outer (.step (.startOpen 0 0 0))))).run
      (sR, sA))) sD = _
  rw [hsm, hS1]
  refine (congrArg (_ <$> ·) ((hrm _ _ sD).trans (congrArg (_ <$> ·)
    (runFrom_liftSubNet_query_bind S _ _ sD)))).trans ?_
  rw [Functor.map_map, map_bind]
  refine ((congrArg (· >>= _) (hf1 sD)).trans (bind_assoc _ _ _)).trans ?_
  refine bind_congr fun r₁ => (pure_bind _ _).trans ?_
  refine ((congrArg (_ <$> ·) (runFrom_liftSubNet_query_bind S _ _ _)).trans
    (map_bind _ _ _)).trans ?_
  refine ((congrArg (· >>= _) (hf2 (f1 sD r₁).2)).trans (bind_assoc _ _ _)).trans ?_
  refine bind_congr fun r₂ => (pure_bind _ _).trans ?_
  exact (congrArg (_ <$> ·) (hrm _ _ _)).trans (Functor.map_map _ _ _)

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
  have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).2 (.inr .ack)
  have h0 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (.inr .ack)
  have h0 := (OracleComp.isCostBounded_map_iff _ _ _).mp h0
  obtain ⟨f3, hf3⟩ := rsfe_poll_back_eq cfg C κ hM (.queryOpen 0 0) (.inr rfl)
    (st₂ (.inr .ack) (.inr .ack))
  have harm : (!(sA.st.party 0).openSt.aborted && (sA.st.party 0).wire.ready.contains 0 &&
      (sA.st.party 0).wire.zeroCommitted && !(sA.st.party 0).openSt.openStarted.contains (0, 0)) =
      true := rfl
  simp only [AuthGMWSimWordState.simStartOpenWord, Finset.notMem_empty, ↓reduceIte,
    decide_eq_true hM, Bool.true_and, harm, AuthGMWSim.qIdealBack, bind_assoc] at h0
  have h0' := (runFrom_liftSubNet_query_bind (reactiveSFESim 1 cfg C κ ∅)
    (.inr (.queryOpen 0 0)) _ (st₂ (.inr .ack) (.inr .ack))) ▸ h0
  rw [hf3] at h0'
  have hbad := (OracleComp.IsCostBounded.liftBind_iff.mp
    (Eq.mp (congrArg (fun p => OracleComp.IsCostBounded _ p _) (bind_assoc _ _ _)) h0')).1
  simp only [Sum.elim_inr] at hbad
  omega

private theorem runFrom_pushProbe_two {I O NQ NR Q R : Type} (π : Protocol 1 I O NQ NR)
    (A : ExecAdversary 1 I O NQ NR Q R) (κ : ℕ) (z : List Bool) (q0 : Q)
    (qI : RoutedNetQ 1 I NQ) (rp : RoutedNetR O NR) (s0 : (A κ ∅).State) (sp : (π κ ∅).State)
    (gg : RoutedNetR O NR → RoutedNetR O NR → R × (A κ ∅).State)
    (hA : ((A κ ∅).handle q0).run s0 =
      (queryNet qI >>= fun r₁ => queryNet qI >>= fun r₂ => pure (gg r₁ r₂)))
    (hP : (ucProtoComp π κ ∅).handle ⟨.netQuery, qI⟩ sp = pure (.emit .netReply rp, sp))
    (k : ℕ) :
    let S := ucTypedPushSystem π A ∅ (pushProbeEnv q0) κ
    ∃ ts st, runFrom S (k + 6) (.initial z)
        ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle s0) sp⟩ = runFrom S k ts st ∧
      ts.output = none ∧ ts.token = .env (.deliver ⟨.advReply, (gg rp rp).1⟩) ∧
      st.env = (some ⟨.inr q0, fun _ => pure true⟩ : Option (UCEnvCont 1 I O Q R)) := by
  intro S
  have ha : (S.comp .adv).handle ⟨.advQuery, q0⟩ (.idle s0) =
      pure (.emit .netQuery qI, .waiting fun r₁ => queryNet qI >>= fun r₂ => pure (gg r₁ r₂)) :=
    congrArg (fun p => ucAdvAction <$> UC.advance p) hA
  have hp : (S.comp .proto).handle ⟨.netQuery, qI⟩ sp = pure (.emit .netReply rp, sp) := hP
  let st0 : SystemState S := ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle s0) sp⟩
  have h1 := runFrom_succ_env_of_pure S (k + 5) (ts := .initial z) (st := st0)
    (out := .emit .advQuery q0) (e' := some ⟨.inr q0, fun _ => pure true⟩) rfl rfl rfl
  have h2 := h1.trans (runFrom_succ_node_of_pure S (k + 4) (i := .adv) (input := ⟨.advQuery, q0⟩)
    rfl rfl (Finset.notMem_empty _) ha)
  have h3 := h2.trans (runFrom_succ_node_of_pure S (k + 3) (i := .proto) (input := ⟨.netQuery, qI⟩)
    rfl rfl (Finset.notMem_empty _) hp)
  have h4 := h3.trans (runFrom_succ_node_of_pure S (k + 2) (i := .adv) (input := ⟨.netReply, rp⟩)
    (out := .emit .netQuery qI) (s' := .waiting fun r₂ => pure (gg rp r₂))
    rfl rfl (Finset.notMem_empty _) rfl)
  have h5 := h4.trans (runFrom_succ_node_of_pure S (k + 1) (i := .proto) (input := ⟨.netQuery, qI⟩)
    rfl rfl (Finset.notMem_empty _) hp)
  have h6 := h5.trans (runFrom_succ_node_of_pure S k (i := .adv) (input := ⟨.netReply, rp⟩)
    (out := .emit .advReply (gg rp rp).1) (s' := .idle (gg rp rp).2)
    rfl rfl (Finset.notMem_empty _) rfl)
  exact ⟨_, _, h6, rfl, rfl, rfl⟩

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
  let sP : ReactiveSFEState 1 := { secParam := κ, canAbort := false }
  obtain ⟨st₂, wrap, hpre⟩ := handle_startOpen_one_pre cfg C κ hM sR rfl sA sD
  let g r₁ r₂ := wrap r₁ r₂ (sA, st₂ r₁ r₂)
  let rep : ReactiveSFEIdealR 1 := .inr (sP.onBackdoor cfg (.query 0)).1
  have hinit : (initSystem SI).eval = PMF.pure
      ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle ((sR, sA), sD)) sP⟩ :=
    eval_init_ucTypedPush_pure (by
      have h1 : (authGMWSimWordOfBC 1 (reactiveSFECap 1 cfg C) κ ∅).init = pure (sR, sA) := rfl
      simp only [reactiveSFESimOfBC, compSim, Machine.comp, hybridSim, hybridSimMachine, h1,
        reactiveSFESim, Finset.not_nonempty_empty, decide_false, sD, M]
      rfl) (by simp only [fReactiveSFE, IdealFunctionality.toProtocol, Finset.not_nonempty_empty,
        decide_false, sP])
  have hadv0 : ((reactiveSFESimOfBC 1 cfg C κ ∅).handle q).run ((sR, sA), sD) =
      queryNet (.inr (.query 0)) >>= fun r₁ => queryNet (.inr (.query 0)) >>= fun r₂ =>
        pure (g r₁ r₂) := by
    rw [hpre]
    simp only [AuthGMWSimWordState.simStartOpenWord, Finset.notMem_empty, ↓reduceIte,
      show (sA.st.party 0).wire.zeroCommitted = false from rfl, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, liftSubNet, OracleComp.interpret_pure, g]
    rfl
  have hstep := runFrom_pushProbe_two (fReactiveSFE 1 cfg F).toProtocol
    (reactiveSFESimOfBC 1 cfg C) κ z q (.inr (.query 0)) rep ((sR, sA), sD) sP g hadv0 rfl
  have h6 : (TypedPush.run SI z 6).eval = PMF.pure none := by
    obtain ⟨_, _, hr, ho, _, _⟩ := hstep 0
    rw [eval_run, hinit, PMF.pure_bind, hr, runFrom_zero, ProbComp.eval_pure, PMF.pure_map, ho]
  have h7 : (TypedPush.run SI z 7).eval = PMF.pure (some true) := by
    obtain ⟨_, st, hr, ho, ht, he⟩ := hstep 1
    have henv : SI.env.handle (.deliver ⟨.advReply, (g rep rep).1⟩) st.env =
        pure (.decide true, none) := congrArg (SI.env.handle _) he
    rw [eval_run, hinit, PMF.pure_bind, hr,
      runFrom_succ_env_of_pure SI 0 ho ht henv, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  refine ⟨fun f hf => eval_run_eq_pure_none_of_le SI z (Nat.lt_succ_iff.mp hf) h6,
    fun f hf => (eval_run_eq_of_none_eq_zero SI z (by simp [h7]) hf).trans h7,
    fun fR hfR fI hfI => ?_⟩
  rw [eval_exec, eval_exec, eval_run_typedPush_pushProbeEnv_five _ ∅ q κ z hfR,
    eval_run_eq_pure_none_of_le SI z (Nat.lt_succ_iff.mp hfI) h6, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne (by decide)

/-- Full-corruption (`Cset = Finset.univ`) reversed fuel-gap sharpness for all `n : ℕ` (including
`n = 0`), reusing `pushProbeEnv` and `eval_run_typedPush_pushProbeEnv_four` (scheduler timeout, not
a protocol attack, valid for every `F` without `hCeval`): because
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
  intro SR SI
  have h2 : (TypedPush.run SI z 2).eval = PMF.pure none := by
    rw [eval_run, eval_init_ucTypedPushSystem]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
    supp_cases hst with ⟨sA, -, sP, -, rfl⟩
    rw [runFrom_succ_env_of_pure SI 1 rfl rfl rfl,
      runFrom_succ_node SI 0 (i := .adv) rfl rfl (Finset.notMem_empty _),
      ProbComp.eval_bind, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun y _ => ?_
    rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    cases y.1 <;> rfl
  have hS0 : (reactiveSFESimOfBC n cfg C κ Finset.univ).IsExtQueryBounded 0 := by
    simpa only [reactiveSFESimOfBCExtBudget, ↓reduceIte] using
      reactiveSFESimOfBC_isExtQueryBounded n cfg C κ Finset.univ
  have hhi : ∀ fuelI ≥ 3, (TypedPush.run SI z fuelI).eval = PMF.pure (some true) := fun f hf => by
    rw [eval_run_ucTypedPushSystem _ _ Finset.univ (pushProbeEnv q) κ z (bZ := 1) (tA := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      hS0 hf, eval_exec_pushProbeEnv, PMF.pure_map]
  refine ⟨fun f hf => eval_run_eq_pure_none_of_le SI z (Nat.lt_succ_iff.mp hf) h2, hhi,
    fun fR hfR fI hfI => ?_⟩
  rw [eval_exec, eval_exec, eval_run_eq_pure_none_of_le SR z (Nat.lt_succ_iff.mp hfR)
      (eval_run_typedPush_pushProbeEnv_four _ Finset.univ q κ z),
    hhi fI hfI, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne (by decide)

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
