/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution

/-!
# State invariants through quantum machine composition

An outer machine's invariant survives composition with any inner machine answering its
imports. A joint invariant may also depend on the inner machine's state. In that case the
step condition runs the outer activation against the actual inner machine and considers
all possible replies to the remaining calls.

## Main results

* `QMachine.Preserves.comp` lifts an outer invariant through composition.
* `QMachine.runState_comp_support_inv` propagates that invariant through a closed run.
* `QMachine.runState_comp_support_joint` propagates an invariant of the pair of states.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- Renaming wires preserves the possible results of calls to devices and ports. -/
theorem mem_support_simulate_wireMap {ιP : Type} {L Q : ιP → Type} {V V' : Type} (f : V ↪ V')
    (p : ProbOracleComp (QPorts V L Q) α) {x : α} :
    x ∈ OracleComp.support (ProbOracleComp.simulate (wireMap f) p) ↔
      x ∈ OracleComp.support p := by
  rw [ProbOracleComp.simulate, OracleComp.support, OracleComp.supportWith_substitute,
    OracleComp.support]
  refine Iff.of_eq (congrArg (fun h => x ∈ OracleComp.supportWith h p) ?_)
  funext q
  rcases q with n | op | ⟨i, e⟩ <;> exact OracleComp.supportWith_query _ _

namespace QMachine

/-- The outer machine's state in the result of a run against a composition. -/
abbrev outerState {Output Outer Inner : Type*} (out : Output × (Outer × Inner)) : Outer :=
  let (_, outer, _) := out
  outer

/-! ### The initial law of a composition -/

/-- Initialization samples the inner machine's state before the outer machine's. -/
theorem comp_init_eval (M : QMachine OA LJ J LE E) (H : QMachine OP LI I LJ J) :
    (M.comp H).init.eval = H.init.eval.bind fun sH => M.init.eval.map (·, sH) := by
  simp only [QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- The outer component of an initial state of a composition is an initial state of the outer
machine. -/
theorem mem_support_comp_init_fst (M : QMachine OA LJ J LE E) (H : QMachine OP LI I LJ J)
    {s : M.State × H.State} (hs : s ∈ (M.comp H).init.eval.support) :
    s.1 ∈ M.init.eval.support := by
  rw [comp_init_eval, PMF.mem_support_bind_iff] at hs
  obtain ⟨sH, -, hs⟩ := hs
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨sM, hsM, rfl⟩ := hs
  exact hsM

/-! ### An activation of a composition, seen from the outer machine -/

/-- For a fixed port and oracle, running the inner machine against the oracle gives
one handler for the outer activation that works for all initial states. -/
theorem runWith_comp_handle_outer (M : QMachine OA LJ J LE E) (H : QMachine OP LI I LJ J)
    (q : ιE) {τ : Type}
    (o : (x : _) → StateT τ PMF (QPorts ((OA ⊕ OP) ⊕ LE q) LI I x)) :
    ∃ o' : (x : _) → StateT (H.State × τ) PMF (QPorts (OA ⊕ LE q) LJ J x),
      ∀ sM sH t,
        ProbOracleComp.runWith o (((M.comp H).handle q).run (sM, sH)) t =
          (ProbOracleComp.runWith o' ((M.handle q).run sM) (sH, t)).map
            fun ⟨⟨reply, outer⟩, inner, oracle⟩ => ((reply, (outer, inner)), oracle) := by
  refine ⟨fun x st => (ProbOracleComp.runWith o
      (((H.below OA (Function.Embedding.refl _)).handle x).run st.1) st.2).map
        fun ⟨⟨reply, inner⟩, state⟩ => (reply, inner, state), ?_⟩
  intro sM sH t
  rw [QMachine.comp_handle_run_below, ProbOracleComp.runWith_map, Machine.runWith_runFrom,
    PMF.map_comp]
  rfl

/-- Composing with any inner machine preserves the outer state invariant. -/
theorem Preserves.comp {M : QMachine OA LJ J LE E} {Inv : M.State → Prop}
    (h : M.Preserves Inv) (H : QMachine OP LI I LJ J) :
    (M.comp H).Preserves fun s => Inv s.1 := by
  rintro q ⟨sM, sH⟩ hs τ o t x hx
  obtain ⟨o', ho'⟩ := runWith_comp_handle_outer M H q o
  rw [ho', PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h q sM hs o' (sH, t) y hy

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- An initial invariant of the outer machine that survives every activation holds
after a run with any closed inner machine. -/
theorem runState_comp_support_inv [Wires OA] [Wires OP] (M : QMachine OA LJ J LE E)
    (H : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J) (Inv : M.State → Prop)
    (hinit : ∀ s ∈ M.init.eval.support, Inv s) (h : M.Preserves Inv)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ ((M.comp H).runState Z ρ).support, Inv (outerState x) :=
  runState_support_inv (M.comp H) (fun s => Inv s.1)
    (fun s hs => hinit s.1 (mem_support_comp_init_fst M H hs)) (h.comp H) Z ρ

/-! ### A machine placed below a caller, and joint invariants -/

/-- The caller's device operations leave the state of the inner machine unchanged. -/
theorem mem_support_below_query_inl (P : QMachine OP LI I LJ J) (OA : Type) {L V : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) (op : QOp (OA ⊕ L)) (s : P.State)
    {x : QDevice (OA ⊕ L) op × P.State}
    (hx : x ∈ OracleComp.support ((P.below OA ρ).runFrom
      (ProbOracleComp.query (spec := QPorts (OA ⊕ L) LJ J) (.inl op)) s)) :
    x.2 = s := by
  rw [Machine.runFrom_query, QMachine.below_handle_inl] at hx
  obtain ⟨a, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  rfl

/-- A port call returns a possible result of the corresponding inner activation. -/
theorem mem_support_below_query_inr (P : QMachine OP LI I LJ J) (OA : Type) {L V : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) (j : ιJ) (f : LJ j ↪ OA ⊕ L) (s : P.State) {x : J j × P.State}
    (hx : x ∈ OracleComp.support ((P.below OA ρ).runFrom
      (ProbOracleComp.query (spec := QPorts (OA ⊕ L) LJ J) (.inr ⟨j, f⟩)) s)) :
    x ∈ OracleComp.support ((P.handle j).run s) := by
  rw [Machine.runFrom_query, QMachine.below_handle_inr, mem_support_simulate_wireMap] at hx
  exact hx

/-- A joint invariant survives a closed run if each outer activation maintains it
when run against the inner machine, for every possible reply to their device calls. -/
theorem runState_comp_support_joint [Wires OA] [Wires OP] (A : QMachine OA LJ J LE E)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (Inv : A.State × P.State → Prop) (hinit : ∀ s ∈ (A.comp P).init.eval.support, Inv s)
    (h : ∀ q sA sP, Inv (sA, sP) → ∀ y ∈ OracleComp.support
      ((P.below OA (Function.Embedding.refl _)).runFrom ((A.handle q).run sA) sP),
        Inv (activationState y, y.2))
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∀ x ∈ ((A.comp P).runState Z ρ).support, Inv x.2 :=
  runState_support_inv (A.comp P) Inv hinit (Preserves.of_support fun q s hs x hx => by
    rw [comp_handle_run_below] at hx
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    exact h q s.1 s.2 hs y hy) Z ρ

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
