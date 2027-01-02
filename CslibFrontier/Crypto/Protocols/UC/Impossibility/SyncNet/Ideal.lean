/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Ideal

/-!
# Ideal-World Zero-Acceptance Theorems for Plain-Model `fSyncNet` Impossibility

This module proves exact ideal-world `PMF.pure false` theorems against `fSyncNet n rounds W` at
`C = empty` for every simulator `Sim` (even computationally unbounded), delegating the generic
query-footprint and invariant machinery to
`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Ideal.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false`:
  packet-delivery impersonation (`forgeEnv`, `sender != (sc k).target`) always outputs `false`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false`:
  PKI-registration impersonation (`forgeEnv`, `sender != (sc k).target`) always outputs `false`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false`:
  two-session MITM packet substitution (`mitmEnv`, `pkt1` absent from honest inputs) always outputs
  `false`.
* `Cslib.Crypto.Protocols.UC.SyncNetImpossibility.eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false`:
  two-session MITM PKI equivocation (`mitmEnv`, `pk1 != pk0`) always outputs `false`.
-/

namespace Cslib.Crypto.Protocols.UC.SyncNetImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability

/-! ### Main ideal-world zero-acceptance theorems -/

/-- Exact ideal-world packet-forgery theorem: against `fSyncNet n rounds W` at `C = empty`, when
`sender != (sc k).target` and `(sc k).pred = hasDeliveredPkt pkt`, every simulator `Sim` (even
computationally unbounded) makes `forgeEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pkt : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ (sc κ).target)
    (hpred : (sc κ).pred = hasDeliveredPkt pkt) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false :=
  exec_ideal_forgeEnv_eq_pure_false_of_pure (fSyncNet n rounds W) P (fun κ => (sc κ).toPlain)
    Sim κ z { corrupt := ∅ } rfl (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun (s : SyncNetState n W) => s.corrupt = ∅ ∧ s.currentRound = 0 ∧ s.ready sender = false)
    (fun _ => True) ⟨rfl, rfl, rfl⟩
    (fun p _ _ (s : SyncNetState n W) ⟨hC, hR, hRd⟩ => by
      dsimp only [SyncNetScenario.toPlain]
      cases p.2 with
      | registerKey _ =>
        refine ⟨?_, ?_, ?_⟩
        · simpa only [SyncNetState.onInput, SyncNetState.registerKey_corrupt] using hC
        · simpa only [SyncNetState.onInput, SyncNetState.registerKey_currentRound] using hR
        · simpa only [SyncNetState.onInput, SyncNetState.registerKey_ready] using hRd
      | readInbox => exact ⟨hC, hR, hRd⟩
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs
        · exact ⟨hC, hR, by simpa [Function.update_of_ne hne] using hRd⟩
        · exact ⟨hC, hR, hRd⟩)
    (fun bq (s : SyncNetState n W) ⟨hC, hR, hRd⟩ => by
      cases bq with
      | inspectKey _ | inspectParty _ => exact ⟨hC, hR, hRd⟩
      | inject _ _ =>
        rw [SyncNetState.onBackdoor_inject_empty _ _ _ hC]
        exact ⟨hC, hR, hRd⟩
      | advanceRound =>
        have hbad : ¬ (s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true) :=
          fun h => Bool.false_ne_true (hRd.symm.trans (h.2 sender (by simp [hC])))
        simp only [SyncNetState.onBackdoor, hbad, ↓reduceIte]
        exact ⟨hC, hR, hRd⟩)
    (fun s ⟨_, hR, _⟩ _ => by
      simp [SyncNetScenario.toPlain, hpred, SyncNetState.onInput, hR, hasDeliveredPkt])
    (fun _ _ _ _ _ _ => trivial)

/-- Exact ideal-world PKI-forgery theorem: against `fSyncNet n rounds W` at `C = empty`, when
`sender != (sc k).target` and `(sc k).pred = hasRegisteredKey sender pk`, every simulator `Sim`
(even computationally unbounded) makes `forgeEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sc : ℕ → SyncNetScenario n W)
    (sender : Fin n) (pk : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ (sc κ).target)
    (hpred : (sc κ).pred = hasRegisteredKey sender pk) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false :=
  exec_ideal_forgeEnv_eq_pure_false_of_pure (fSyncNet n rounds W) P (fun κ => (sc κ).toPlain)
    Sim κ z { corrupt := ∅ } rfl (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun (s : SyncNetState n W) => s.pks sender = none) (fun _ => True) rfl
    (fun p _ _ (s : SyncNetState n W) hp => by
      dsimp only [SyncNetScenario.toPlain]
      cases p.2 with
      | registerKey _ =>
        simpa [SyncNetState.onInput, SyncNetState.registerKey_pks_ne s hne] using hp
      | readInbox => exact hp
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs <;> exact hp)
    (fun bq (s : SyncNetState n W) hp => by simpa [SyncNetState.onBackdoor_pks] using hp)
    (fun s hp _ => by
      simp [SyncNetScenario.toPlain, hpred, SyncNetState.onInput, hp, hasRegisteredKey])
    (fun _ _ _ _ _ _ => trivial)

/-- Exact ideal-world two-session MITM packet-substitution theorem: against `fSyncNet n rounds W`
at `C = empty`, if no honest input submits `pkt1`, every simulator `Sim` (even unbounded) makes
`mitmEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pkt1 : W)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (htB : (scB κ).target = target)
    (hpredB : (scB κ).pred = hasDeliveredPkt pkt1)
    (hnoA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True)
    (hnoB : ∀ q ∈ (scB κ).inputs, q.1 = target →
      match q.2 with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (mitmEnv P sender target scA scB) κ z).eval =
      PMF.pure false := by
  let Inv (s : SyncNetState n W) : Prop :=
    s.corrupt = ∅ ∧ (∀ p, pkt1 ∉ s.outbox p) ∧ pkt1 ∉ s.prevHonest ∧
      (∀ j, s.injected j = ∅) ∧ (∀ j, s.prevInjected j = ∅)
  have stepIn (i : Fin n) (x : SyncNetIn W)
      (hx : match x with | .sendRound _ pkts => pkt1 ∉ pkts | _ => True) (s : SyncNetState n W)
      (hs : Inv s) : Inv (s.onInput rounds i x).2 := by
    obtain ⟨hC, hO, hPH, hI, hPI⟩ := hs
    cases x with
    | registerKey _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_corrupt] using hC
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_outbox] using hO
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_prevHonest] using hPH
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_injected] using hI
      · simpa only [SyncNetState.onInput, SyncNetState.registerKey_prevInjected] using hPI
    | readInbox => exact ⟨hC, hO, hPH, hI, hPI⟩
    | sendRound _ _ =>
      dsimp only [SyncNetState.onInput]
      split_ifs
      · refine ⟨hC, fun p => ?_, hPH, hI, hPI⟩
        rcases eq_or_ne p i with rfl | hpi
        · simpa using hx
        · simpa [Function.update_of_ne hpi] using hO p
      · exact ⟨hC, hO, hPH, hI, hPI⟩
  exact exec_ideal_mitmEnv_eq_pure_false_of_pure (fSyncNet n rounds W) P sender target
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) Sim κ z htB
    { corrupt := ∅ } rfl (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds)
    (fun _ _ _ => rfl) (fun _ _ => rfl) Inv (fun _ => True)
    ⟨rfl, fun _ => Finset.notMem_empty _, Finset.notMem_empty _, fun _ => rfl, fun _ => rfl⟩
    (fun p hp hi s hs => stepIn sender p.2 (hnoA p hp hi) s hs) (fun _ _ hs => hs)
    (fun p hp hi s hs => stepIn target p.2 (hnoB p hp hi) s hs)
    (fun bq s ⟨hC, hO, hPH, hI, hPI⟩ => by
      cases bq with
      | inspectKey _ | inspectParty _ => exact ⟨hC, hO, hPH, hI, hPI⟩
      | inject _ _ =>
        rw [SyncNetState.onBackdoor_inject_empty _ _ _ hC]
        exact ⟨hC, hO, hPH, hI, hPI⟩
      | advanceRound =>
        dsimp only [SyncNetState.onBackdoor]
        split_ifs
        · refine ⟨hC, fun _ => Finset.notMem_empty _, ?_, fun _ => rfl, hI⟩
          rw [mem_honestOutboxPkts_iff]
          rintro ⟨p, _, hp⟩
          exact hO p hp
        · exact ⟨hC, hO, hPH, hI, hPI⟩)
    (fun s ⟨_, _, hPH, _, hPI⟩ _ => by
      simp only [SyncNetScenario.toPlain, hpredB, SyncNetState.onInput, hasDeliveredPkt,
        decide_eq_false_iff_not]
      split_ifs
      · exact Finset.notMem_empty _
      · simp [SyncNetState.prevInbox, hPI target, hPH])
    (fun _ _ _ _ _ _ => trivial)

/-- Exact ideal-world two-session MITM PKI-equivocation theorem: against `fSyncNet n rounds W` at
`C = empty`, if `pk1 != pk0` and Session A registers at most `pk0` at `sender`, every simulator
`Sim` (even unbounded) makes `mitmEnv` output `false` with probability `1`. -/
public theorem eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false {n rounds : ℕ} {W S Msg : Type}
    [DecidableEq W] (P : PlainSyncNetProtocol n W S Msg) (sender target : Fin n)
    (scA scB : ℕ → SyncNetScenario n W) (pk0 pk1 : List Bool)
    (Sim : ExecAdversary n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W)
      (RoutedNetQ n (SyncNetIn W) (PlainSyncNetNetQ n Msg))
      (RoutedNetR (SyncNetOut n W) (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : sender ≠ target) (hpk : pk1 ≠ pk0)
    (htB : (scB κ).target = target) (hpredB : (scB κ).pred = hasRegisteredKey sender pk1)
    (hkeyA : ∀ q ∈ (scA κ).inputs, q.1 = sender →
      match q.2 with | .registerKey pk => pk = pk0 | _ => True) :
    (exec (fSyncNet n rounds W).toProtocol Sim ∅ (mitmEnv P sender target scA scB) κ z).eval =
      PMF.pure false :=
  exec_ideal_mitmEnv_eq_pure_false_of_pure (fSyncNet n rounds W) P sender target
    (fun κ => (scA κ).toPlain) (fun κ => (scB κ).toPlain) Sim κ z htB
    { corrupt := ∅ } rfl (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun (s : SyncNetState n W) => s.pks sender = none ∨ s.pks sender = some pk0)
    (fun _ => True) (Or.inl rfl)
    (fun p hp hi (s : SyncNetState n W) hs => by
      have hk := hkeyA p hp hi
      rcases p with ⟨j, y⟩
      cases y with
      | registerKey k =>
        change k = pk0 at hk
        subst hk
        dsimp only [SyncNetState.onInput, SyncNetState.registerKey]
        split_ifs
        · exact Or.inr (Function.update_self sender (some k) s.pks)
        · exact hs
      | readInbox => exact hs
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs <;> exact hs)
    (fun _ _ hs => hs)
    (fun p _ _ (s : SyncNetState n W) hs => by
      cases p.2 with
      | registerKey _ =>
        simpa [SyncNetState.onInput, SyncNetState.registerKey_pks_ne s hne] using hs
      | readInbox => exact hs
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs <;> exact hs)
    (fun bq (s : SyncNetState n W) hs => by simpa [SyncNetState.onBackdoor_pks] using hs)
    (fun s hs _ => by
      rcases hs with h0 | h1
      · simp [SyncNetScenario.toPlain, hpredB, SyncNetState.onInput, h0, hasRegisteredKey]
      · simp [SyncNetScenario.toPlain, hpredB, SyncNetState.onInput, h1, hasRegisteredKey,
          Ne.symm hpk])
    (fun _ _ _ _ _ _ => trivial)

end Cslib.Crypto.Protocols.UC.SyncNetImpossibility
