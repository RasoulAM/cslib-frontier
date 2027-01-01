/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW.Defs
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Impossibility.MultiPartyPlain.Ideal
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Ideal-World Zero-Acceptance Theorems for Plain-Model `fAuthGMW` Impossibility

This module proves exact ideal-world `PMF.pure false` theorems against `fAuthGMW n cap` at
`C = empty` for every simulator `Sim` (even computationally unbounded), reusing the polymorphic
pure-functionality engine
(`CslibFrontier/Crypto/Protocols/UC/Impossibility/MultiPartyPlain/Ideal.lean`),
`execMachine_fAuthGMW_inv` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMWConcrete.lean`),
and the frame lemmas of `CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean`.

Also includes closed non-vacuous `private example` witnesses showing that `fAuthGMW 2 (fun _ => 1)`
with an explicit simulator achieves `PMF.pure true` on honest two-party runs (`queryWire 0` and
`queryOpen 0` for both `b = false` and `b = true`), contrasting with `PMF.pure false` on `forgeEnv`
and `mitmEnv`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.eval_exec_fAuthGMW_forgeEnv_eq_pure_false`:
  single-session impersonation (`forgeEnv`, `peer != (sc k).target`, `(sc k).pred none = false`,
  for any `poll : AuthGMWInput n`) always outputs `false` against `fAuthGMW n cap`.
* `Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false`:
  two-session MITM wire-bit equivocation (`mitmEnv`, `owner != target`, `b1 != b0`) always outputs
  `false` against `fAuthGMW n cap`.
-/

namespace Cslib.Crypto.Protocols.UC.AuthGMWImpossibility

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.MultiPartyPlain
open Cslib.Probability

/-! ### `fAuthGMW`-specific invariant helpers -/

private theorem onBackdoor_noAbort {n : ℕ} (bq : AuthGMWBackQ n) {s : AuthGMWState n}
    (hc : s.canAbort = false) (ha : s.aborted = false) :
    (s.onBackdoor bq).2.canAbort = false ∧ (s.onBackdoor bq).2.aborted = false := by
  cases bq with
  | abort =>
    rw [AuthGMWState.onBackdoor_abort_of_not_canAbort hc]
    exact ⟨hc, ha⟩
  | deliverWire _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs
    · cases s.evalWireOp _ _ <;> exact ⟨hc, ha⟩
    · exact ⟨hc, ha⟩
  | queryWire _ _ | queryOpen _ _ | deliverOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact ⟨hc, ha⟩

private theorem wireBitInv_onInput_owner {n : ℕ} {w : ℕ} {owner : Fin n} {b₀ : Bool}
    {x : AuthGMWInput n} (hx : WireCommittedTo w owner b₀ x) {s : AuthGMWState n}
    (hcmd : s.wireCmd w owner = none ∨ s.wireCmd w owner = some (.input owner))
    (hin : s.inputVal w owner = none ∨ s.inputVal w owner = some b₀) :
    ((s.onInput owner x).2.wireCmd w owner = none ∨
        (s.onInput owner x).2.wireCmd w owner = some (.input owner)) ∧
      ((s.onInput owner x).2.inputVal w owner = none ∨
        (s.onInput owner x).2.inputVal w owner = some b₀) := by
  cases x with
  | commitInput w' o' b' =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with h1 h2
    · rcases eq_or_ne w w' with rfl | hw
      · obtain ⟨rfl, rfl⟩ := hx rfl
        exact ⟨Or.inr (by simp), Or.inr (by simp)⟩
      · exact ⟨by simpa [hw] using hcmd, by simpa [hw] using hin⟩
    · rcases eq_or_ne w w' with rfl | hw
      · exact absurd (hx rfl).1.symm h2
      · exact ⟨by simpa [hw] using hcmd, hin⟩
    · exact ⟨hcmd, hin⟩
  | gate w' op =>
    dsimp only [AuthGMWState.onInput]
    split_ifs
    · exact ⟨by simpa [Ne.symm hx] using hcmd, hin⟩
    · exact ⟨hcmd, hin⟩
  | openTo _ _ | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> exact ⟨hcmd, hin⟩

/-! ### Main ideal-world zero-acceptance theorems -/

/-- Exact ideal-world single-session impersonation theorem: against `fAuthGMW n cap` at `C = empty`,
whenever some peer `peer != (sc k).target` exists and `(sc k).pred none = false`, every simulator
`Sim` (even computationally unbounded) makes `forgeEnv` output `false` with probability `1` for any
final poll input `(sc k).poll : AuthGMWInput n`. -/
public theorem eval_exec_fAuthGMW_forgeEnv_eq_pure_false {n : ℕ} {S Msg : Type} (cap : ℕ → ℕ)
    (P : PlainAuthGMWProtocol n S Msg) (sc : ℕ → AuthGMWScenario n) (peer : Fin n)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : peer ≠ (sc κ).target) (hpred : (sc κ).pred none = false) :
    (exec (fAuthGMW n cap).toProtocol Sim ∅ (forgeEnv P sc) κ z).eval = PMF.pure false := by
  refine exec_ideal_forgeEnv_eq_pure_false_of_pure (fAuthGMW n cap) P sc Sim κ z
    { cap := cap κ, canAbort := false } rfl AuthGMWState.onInput AuthGMWState.onBackdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s => s.canAbort = false ∧ s.aborted = false ∧ ∀ w, s.wireCmd w peer = none)
    (AuthGMWExecInv n (cap κ)) ⟨rfl, rfl, fun _ => rfl⟩
    (fun p _ _ s ⟨hc, ha, hw⟩ => by
      have hf := AuthGMWState.onInput_frame (sc κ).target p.2 s
      exact ⟨(AuthGMWState.onInput_canAbort _ _ s).trans hc, hf.2.2.2.1.trans ha,
        fun w => (hf.2.2.2.2.1 w peer hne).trans (hw w)⟩)
    (fun bq s ⟨hc, ha, hw⟩ => by
      obtain ⟨hc', ha'⟩ := onBackdoor_noAbort bq hc ha
      exact ⟨hc', ha', fun w => by rw [(AuthGMWState.onBackdoor_fields bq s).2.1, hw w]⟩)
    (fun s ⟨_, ha, hw⟩ hex => ?_)
    (fun pre _ _ _ hst₀ hpre => execMachine_fAuthGMW_inv cap Sim κ ∅ pre hst₀ hpre)
  have hwireNone (w : ℕ) : s.wires w = none := by
    cases h : s.wires w with
    | none => rfl
    | some v =>
      obtain ⟨_, op, _, hall, _⟩ := hex.wires_spec w v h
      have h1 := hall peer
      rw [hw w] at h1
      cases h1
  cases hp : (sc κ).poll with
  | commitInput _ _ _ | gate _ _ | openTo _ _ =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> exact hpred
  | queryWire w => simp [AuthGMWState.onInput, hwireNone w, ha, hpred]
  | queryOpen w =>
    have hop : s.opened w (sc κ).target = false := by
      cases h : s.opened w (sc κ).target with
      | false => rfl
      | true =>
        have hws := (hex.opened_spec w (sc κ).target h).2.1
        simp [hwireNone w] at hws
    simp [AuthGMWState.onInput, hop, ha, hpred]

/-- Exact ideal-world two-session MITM wire-bit equivocation theorem: against `fAuthGMW n cap` at
`C = empty`, when `owner != target`, `b1 != b0`, Session A's inputs at `owner` (and final poll if
`(scA k).target = owner`) satisfy `WireCommittedTo w owner b0`, and Session B polls `queryOpen w`
checking `hasOpenedBit b1` at `target`, every simulator `Sim` (even unbounded) makes `mitmEnv`
output `false` with probability `1`. -/
public theorem eval_exec_fAuthGMW_mitmEnv_equiv_eq_pure_false {n : ℕ} {S Msg : Type}
    (cap : ℕ → ℕ) (P : PlainAuthGMWProtocol n S Msg) (owner target : Fin n)
    (scA scB : ℕ → AuthGMWScenario n) (w : ℕ) (b₀ b₁ : Bool)
    (Sim : ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) (PlainAuthGMWNetQ n Msg))
      (RoutedNetR AuthGMWOutput (Option Msg)))
    (κ : ℕ) (z : List Bool) (hne : owner ≠ target) (hb : b₁ ≠ b₀)
    (htB : (scB κ).target = target) (hpollB : (scB κ).poll = .queryOpen w)
    (hpredB : (scB κ).pred = hasOpenedBit b₁)
    (hA : ∀ q ∈ (scA κ).inputs, q.1 = owner → WireCommittedTo w owner b₀ q.2)
    (hPollA : (scA κ).target = owner → WireCommittedTo w owner b₀ (scA κ).poll) :
    (exec (fAuthGMW n cap).toProtocol Sim ∅ (mitmEnv P owner target scA scB) κ z).eval =
      PMF.pure false := by
  let Inv (s : AuthGMWState n) : Prop :=
    s.canAbort = false ∧ s.aborted = false ∧
      (s.wireCmd w owner = none ∨ s.wireCmd w owner = some (.input owner)) ∧
      (s.inputVal w owner = none ∨ s.inputVal w owner = some b₀)
  have stepOwner {x : AuthGMWInput n} (hx : WireCommittedTo w owner b₀ x) {s : AuthGMWState n}
      (hs : Inv s) : Inv (s.onInput owner x).2 := by
    obtain ⟨hc, ha, hcmd, hin⟩ := hs
    obtain ⟨hcmd', hin'⟩ := wireBitInv_onInput_owner hx hcmd hin
    exact ⟨(AuthGMWState.onInput_canAbort _ _ s).trans hc,
      (AuthGMWState.onInput_frame owner x s).2.2.2.1.trans ha, hcmd', hin'⟩
  refine exec_ideal_mitmEnv_eq_pure_false_of_pure (fAuthGMW n cap) P owner target scA scB Sim κ z
    htB { cap := cap κ, canAbort := false } rfl AuthGMWState.onInput AuthGMWState.onBackdoor
    (fun _ _ _ => rfl) (fun _ _ => rfl) Inv (AuthGMWExecInv n (cap κ))
    ⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    (fun p hp hi _ hs => stepOwner (hA p hp hi) hs)
    (fun htA _ hs => stepOwner (hPollA htA) hs)
    (fun p _ _ s ⟨hc, ha, hcmd, hin⟩ =>
      let hf := AuthGMWState.onInput_frame target p.2 s
      ⟨(AuthGMWState.onInput_canAbort _ _ s).trans hc, hf.2.2.2.1.trans ha,
        (hf.2.2.2.2.1 w owner hne).symm ▸ hcmd, (hf.2.2.2.2.2.1 w owner hne).symm ▸ hin⟩)
    (fun bq s ⟨hc, ha, hcmd, hin⟩ =>
      let ⟨hc', ha'⟩ := onBackdoor_noAbort bq hc ha
      let hf := AuthGMWState.onBackdoor_fields bq s
      ⟨hc', ha', hf.2.1.symm ▸ hcmd, hf.2.2.1.symm ▸ hin⟩)
    (fun s ⟨_, ha, hcmd, hin⟩ hex => ?_)
    (fun pre _ _ _ hst₀ hpre => execMachine_fAuthGMW_inv cap Sim κ ∅ pre hst₀ hpre)
  simp only [hpollB, hpredB, AuthGMWState.onInput, ha, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · cases hw : s.wires w with
    | none => rfl
    | some v =>
      obtain ⟨_, op, _, hall, hev⟩ := hex.wires_spec w v hw
      rcases hcmd with hnone | hsome
      · exact absurd (hnone.symm.trans (hall owner)) (by simp)
      · cases hsome.symm.trans (hall owner)
        rcases hin with hnone | hval
        · exact absurd (hnone.symm.trans hev) (by simp)
        · cases hval.symm.trans hev
          simp [hasOpenedBit, Ne.symm hb]
  · rfl

/-! ### Non-degenerate ideal-world honesty witness -/

/-- Explicit ideal-world simulator that delivers wire `0` (input of party `0`) and opens wire `0`
to party `1` whenever queried on the network port. -/
private def idealDeliverSim :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      (RoutedNetQ 2 (AuthGMWInput 2) (PlainAuthGMWNetQ 2 Unit))
      (RoutedNetR AuthGMWOutput (Option Unit)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun _ _ => do
        let _ ← queryNet (.inr (.deliverWire 0 (.input 0)))
        let _ ← queryNet (.inr (.deliverOpen 0 1))
        pure (.inr none, ()) }

private noncomputable abbrev idealDeliverM :=
  execMachine (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim 0 ∅

private noncomputable abbrev idealDeliverSt (s : AuthGMWState 2) : idealDeliverM.State := ((), s)

private theorem idealDeliver_stepIn {α : Type} (i : Fin 2) (x : AuthGMWInput 2)
    (s : AuthGMWState 2) (k : Option AuthGMWOutput → ProbOracleComp _ α) :
    idealDeliverM.runFrom (queryParty i x >>= k) (idealDeliverSt s) =
      idealDeliverM.runFrom (k (s.onInput i x).1) (idealDeliverSt (s.onInput i x).2) := by
  have hIn : (idealDeliverM.handle (.inl (i, x))).run (idealDeliverSt s) =
      pure ((s.onInput i x).1, idealDeliverSt (s.onInput i x).2) :=
    execMachine_ideal_handle_inl_of_pure (fAuthGMW 2 (fun _ => 1)) idealDeliverSim 0 ∅
      (Finset.notMem_empty i) x (idealDeliverSt s) rfl
  rw [queryParty, Machine.runFrom_bind, Machine.runFrom_query, hIn, pure_bind]

private theorem idealDeliver_stepAdv {α : Type}
    (q : RoutedNetQ 2 (AuthGMWInput 2) (PlainAuthGMWNetQ 2 Unit)) (s : AuthGMWState 2)
    (k : RoutedNetR AuthGMWOutput (Option Unit) → ProbOracleComp _ α) :
    idealDeliverM.runFrom (queryAdv q >>= k) (idealDeliverSt s) =
      idealDeliverM.runFrom (k (.inr none))
        (idealDeliverSt ((s.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
          (.deliverOpen 0 1)).2) := by
  have hAdv : (idealDeliverM.handle (.inr q)).run (idealDeliverSt s) =
      pure (.inr none, idealDeliverSt ((s.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
        (.deliverOpen 0 1)).2) := by
    refine (execMachine_handle_inr (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim 0 ∅ q
      (idealDeliverSt s)).trans ?_
    uc_norm [idealDeliverSim, queryNet, liftNet, corruptRouter_handle_inr_inr, fAuthGMW,
      IdealFunctionality.toProtocol, idealDeliverSt]
  rw [queryAdv, Machine.runFrom_bind, Machine.runFrom_query, hAdv, pure_bind]

-- Closed non-vacuous ideal-world witness: when both honest parties participate in `fAuthGMW 2`
-- with `cap = fun _ => 1`, `idealDeliverSim` makes `honestEnv` output `true` with probability `1`
-- for both `b = false` and `b = true` on `queryOpen 0`.
private example (b : Bool) :
    (exec (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim ∅
      (honestEnv Unit fun _ =>
        { preSched := []
          inputs := [(0, .commitInput 0 0 b), (1, .commitInput 0 0 false),
            (0, .openTo 0 1), (1, .openTo 0 1)]
          postSched := [(0, 1)]
          target := 1
          poll := .queryOpen 0
          pred := hasOpenedBit b }) 0 []).eval = PMF.pure true := by
  have hInit : idealDeliverM.init = pure (idealDeliverSt { cap := 1, canAbort := false }) :=
    execMachine_ideal_init_of_pure_pair (fAuthGMW 2 (fun _ => 1)) idealDeliverSim 0 ∅ rfl rfl
  rw [exec, Machine.run, Machine.link]
  change (Machine.closeProgram (ProbOracleComp.sample idealDeliverM.init >>= fun st =>
    Prod.fst <$> idealDeliverM.runFrom _ st)).eval = PMF.pure true
  rw [hInit, ProbOracleComp.sample_pure, pure_bind]
  simp only [honestEnv, runHonestSched, runHonestInputs, bind_assoc, pure_bind]
  rw [idealDeliver_stepIn, idealDeliver_stepIn, idealDeliver_stepIn, idealDeliver_stepIn,
    idealDeliver_stepAdv]
  dsimp only
  rw [pure_bind, idealDeliver_stepIn, Machine.runFrom_pure]
  have hres :
      (((((((AuthGMWState.onInput 0 (.commitInput 0 0 b)
        ({ cap := 1 } : AuthGMWState 2)).2.onInput 1
        (.commitInput 0 0 false)).2.onInput 0 (.openTo 0 1)).2.onInput 1
        (.openTo 0 1)).2.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
        (.deliverOpen 0 1)).2.onInput 1 (.queryOpen 0)).1 = some (.opened b) := by
    cases b <;> simp [AuthGMWState.onInput, AuthGMWState.onBackdoor, AuthGMWState.evalWireOp,
      AuthGMWWireOp.inBounds, Fin.forall_fin_two]
  simp [hres, hasOpenedBit]

-- Closed non-vacuous ideal-world witness for `queryWire 0` (`hasWireReady`) on `fAuthGMW 2`.
private example :
    (exec (fAuthGMW 2 (fun _ => 1)).toProtocol idealDeliverSim ∅
      (honestEnv Unit fun _ =>
        { preSched := []
          inputs := [(0, .commitInput 0 0 true), (1, .commitInput 0 0 false)]
          postSched := [(0, 1)]
          target := 1
          poll := .queryWire 0
          pred := hasWireReady }) 0 []).eval = PMF.pure true := by
  have hInit : idealDeliverM.init = pure (idealDeliverSt { cap := 1, canAbort := false }) :=
    execMachine_ideal_init_of_pure_pair (fAuthGMW 2 (fun _ => 1)) idealDeliverSim 0 ∅ rfl rfl
  rw [exec, Machine.run, Machine.link]
  change (Machine.closeProgram (ProbOracleComp.sample idealDeliverM.init >>= fun st =>
    Prod.fst <$> idealDeliverM.runFrom _ st)).eval = PMF.pure true
  rw [hInit, ProbOracleComp.sample_pure, pure_bind]
  simp only [honestEnv, runHonestSched, runHonestInputs, bind_assoc, pure_bind]
  rw [idealDeliver_stepIn, idealDeliver_stepIn, idealDeliver_stepAdv]
  dsimp only
  rw [pure_bind, idealDeliver_stepIn, Machine.runFrom_pure]
  have hres :
      (((((AuthGMWState.onInput 0 (.commitInput 0 0 true)
        ({ cap := 1 } : AuthGMWState 2)).2.onInput 1
        (.commitInput 0 0 false)).2.onBackdoor (.deliverWire 0 (.input 0))).2.onBackdoor
        (.deliverOpen 0 1)).2.onInput 1 (.queryWire 0)).1 = some .wireReady := by
    simp [AuthGMWState.onInput, AuthGMWState.onBackdoor, AuthGMWState.evalWireOp,
      AuthGMWWireOp.inBounds, Fin.forall_fin_two]
  simp [hres, hasWireReady]

end Cslib.Crypto.Protocols.UC.AuthGMWImpossibility
