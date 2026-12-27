/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-!
# State invariants of closed quantum machines

An activation may operate on borrowed wires and call other ports. Its state invariant
must hold for each supported outcome of the activation against every stateful oracle.
A closed machine then keeps the invariant through an arbitrary adaptive caller, including
device operations made by the caller between port calls.

## Main definitions

* `QMachine.Preserves` requires an invariant to survive each activation from a state
  satisfying it, independently of the oracle answering the activation.

## Main results

* `QMachine.Preserves.of_support` reduces preservation to checking possible replies.
* `QMachine.runState_support_inv` propagates an initial invariant to every final state
  in the support of a closed execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O ιI ιE α : Type} {LI I : ιI → Type} {LE E : ιE → Type}

namespace QMachine

/-- The state returned by an activation run against a stateful oracle. -/
abbrev activationState {Reply State OracleState : Type*} (out : (Reply × State) × OracleState) :
    State :=
  let ((_, state), _) := out
  state

/-- Every activation starting in a state satisfying `Inv` ends in a state satisfying
`Inv`, for every oracle answering the device operations and import calls. -/
@[expose] def Preserves (M : QMachine O LI I LE E) (Inv : M.State → Prop) : Prop :=
  ∀ (q : ιE) (s : M.State), Inv s → ∀ {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts (O ⊕ LE q) LI I x)) (t : τ)
    (x : (E q × M.State) × τ),
    x ∈ (ProbOracleComp.runWith oracle ((M.handle q).run s) t).support → Inv (activationState x)

/-- It suffices to check preservation for all possible replies. -/
theorem Preserves.of_support {M : QMachine O LI I LE E} {Inv : M.State → Prop}
    (h : ∀ q s, Inv s → ∀ x ∈ OracleComp.support ((M.handle q).run s), Inv x.2) :
    M.Preserves Inv := by
  intro q s hs τ oracle t x hx
  exact h q s hs x.1 (ProbOracleComp.mem_support_of_mem oracle (s := t) (s' := x.2) hx)

-- A latch returns its old value and writes `b`. The initially clear bit stays clear
-- exactly when the write also clears it.
private example (b : Bool) :
    let M : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
        (fun _ : Unit => Empty) (fun _ => Bool) :=
      ⟨Bool, pure false, fun _ s => pure (s, b)⟩
    M.Preserves (· = false) ↔ b = false := by
  intro M
  constructor
  · intro h
    let o : (x : _) → StateT Unit PMF
        (QPorts (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty x) :=
      fun x => by
        rcases x with ⟨_, _, _ | _⟩ | ⟨i, _⟩
        · exact fun s => PMF.pure ((), s)
        · exact fun s => PMF.pure (fun _ => false, s)
        · cases i
    apply h () false rfl o () ((false, b), ())
    change ((false, b), ()) ∈ (ProbOracleComp.runWith o (pure (false, b)) ()).support
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff]
  · intro hb
    apply Preserves.of_support
    intro q s _ x hx
    have h : x = (s, b) := hx
    rw [h]
    exact hb

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Lending wires along `e` runs the activation against the closed device with its
wires placed by `resolve e`. This exposes the oracle used to instantiate `Preserves`. -/
theorem closedCall_inr_eq_map
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (i : ιE) (e : LE i ↪ WZ)
    (st : M.State × DeviceState (Wires.card (WZ ⊕ O)) Ref Unit) :
    closedCall M WZ Ref (.inr ⟨i, e⟩) st =
      (ProbOracleComp.runWith
        (fun x => ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (wireMap (resolve e) x))
        ((M.handle i).run st.1) st.2).map
        fun ⟨⟨reply, state⟩, device⟩ => (reply, state, device) := by
  rw [closedCall_inr, ProbOracleComp.runWith_simulate]

/-- An initial invariant preserved by every activation holds after any closed run. -/
theorem runState_support_inv
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E) (Inv : M.State → Prop)
    (hinit : ∀ s ∈ M.init.eval.support, Inv s) (h : M.Preserves Inv)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ (M.runState Z ρ).support, Inv x.2 := by
  intro x hx
  rw [QMachine.runState_eq_closedCall, PMF.mem_support_bind_iff] at hx
  obtain ⟨s, hs, hx⟩ := hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ProbOracleComp.runWith_invariant (closedCall M WZ Ref) (fun st => Inv st.1) ?_ Z _
    (hinit s hs) y.1 y.2 hy
  rintro (op | ⟨i, e⟩) st hst a st' hz
  · rw [QMachine.closedCall_inl, PMF.mem_support_map_iff] at hz
    obtain ⟨w, -, ⟨⟩⟩ := hz
    exact hst
  · rw [QMachine.closedCall_inr_eq_map, PMF.mem_support_map_iff] at hz
    obtain ⟨w, hw, ⟨⟩⟩ := hz
    exact h i st.1 hst _ st.2 w hw

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
