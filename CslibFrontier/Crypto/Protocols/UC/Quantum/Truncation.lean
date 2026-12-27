/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
public import CslibFrontier.Languages.Probabilistic.Oracle.UntilCall

/-!
# Stopping a closed quantum machine at a port reply

A stopping rule may inspect the port and its classical reply. The caller's private
samples and device operations never trigger the rule.

## Main definitions

* `QMachine.portStop` extends a port rule to all of the caller's queries.

## Main results

* `QMachine.runState_map_obs_eq_untilCall` identifies the final law of a record frozen
  at the stopping call with its law after the stopped run.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιE : Type} {LE : ιE → Type} {E : ιE → Type} {α β : Type}

namespace QMachine

/-- Apply the stopping rule to port calls only. -/
@[expose] def portStop {WZ : Type} (stop : (q : ιE) → E q → Option β) :
    (i : ℕ ⊕ (QOp WZ ⊕ (Σ q : ιE, LE q ↪ WZ))) → probOracleSpec (QPorts WZ LE E) i → Option β
  | .inr (.inr ⟨q, _⟩), r => stop q r
  | .inr (.inl _), _ => none
  | .inl _, _ => none

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- If every stopping reply freezes a record and subsequent activations preserve it,
the final record has the same law for every caller stopped at its first such reply. -/
theorem runState_map_obs_eq_untilCall
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (stop : (q : ιE) → E q → Option β) (frozen : M.State → Prop) {X : Type} (obs : M.State → X)
    (hstop : ∀ (q : ιE) (s : M.State) {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × M.State) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support →
        (let (reply, state) := x.1; (stop q reply).isSome → frozen state))
    (hfrozen : ∀ (q : ιE) (s : M.State), frozen s → ∀ {τ : Type}
      (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) (fun _ : Empty => Empty)
        OracleSpec.empty x)) (t : τ) (x : (E q × M.State) × τ),
      x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support →
        frozen (activationState x) ∧ obs (activationState x) = obs s)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (M.runState Z ρ).map (fun x => obs x.2) =
      (M.runState (OracleComp.untilCall (portStop stop) Z) ρ).map (fun x => obs x.2) := by
  rw [runState_eq_closedCall, runState_eq_closedCall, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  unfold ProbOracleComp.runWith
  refine OracleComp.runWith_map_obs_eq_untilCall (portStop stop) _
    (fun st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit => frozen st.1)
    (fun st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit => obs st.1)
    (fun i st x hx hs => ?_) (fun i st hst x hx => ?_) Z _
  · rcases i with n | op | ⟨q, e⟩
    · simp [portStop] at hs
    · simp [portStop] at hs
    · change x ∈ (closedCall M WZ Ref (.inr ⟨q, e⟩) st).support at hx
      rw [closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hstop q st.1 _ st.2 y hy hs
  · rcases i with n | op | ⟨q, e⟩
    · change x ∈ ((ProbComp.unifOracle n).map (·, st)).support at hx
      obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      exact ⟨hst, rfl⟩
    · change x ∈ (closedCall M WZ Ref (.inl op) st).support at hx
      rw [closedCall_inl, PMF.mem_support_map_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨hst, rfl⟩
    · change x ∈ (closedCall M WZ Ref (.inr ⟨q, e⟩) st).support at hx
      rw [closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hfrozen q st.1 hst _ st.2 y hy

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
