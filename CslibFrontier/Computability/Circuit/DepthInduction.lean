/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Depth

/-!
# Relational and Depth-Indexed Induction for Circuit Evaluation

This module lifts `Program.trace_rel` and `Program.wire_induction` from
`CslibFrontier/Computability/Circuit/Program.lean` and `Depth.lean` to two reusable induction
principles for arbitrary circuits `Circuit σ n m`:

* `Cslib.Circuits.Circuit.eval_rel`: lifts a relation `R : U → V → Prop` preserved by every
  operation `op : σ.Op` from inputs to every output wire of `C`.
* `Cslib.Circuits.Program.trace_depth_bound` and `Cslib.Circuits.Circuit.eval_depth_bound`:
  propagate a monotone depth-indexed predicate `P : ℕ → U → Prop` from depth `0` on inputs through
  each gate (`d ↦ d + 1`) to depth `C.depth` on every circuit output.

## Main results

* `Cslib.Circuits.Circuit.eval_rel`: relational preservation across two interpretations of a
  circuit.
* `Cslib.Circuits.Program.trace_depth_bound`: depth-indexed invariant along a program trace.
* `Cslib.Circuits.Circuit.eval_depth_bound`: depth-indexed invariant on circuit outputs.
-/

public section

namespace Cslib.Circuits

variable {σ : Signature} {U V : Type*} {n g m : ℕ}

/-- Two interpretations preserve a relation on every circuit output if the inputs are related and
every operation preserves the relation. -/
theorem Circuit.eval_rel (I : Interpretation σ U) (J : Interpretation σ V) (R : U → V → Prop)
    (hstep : ∀ (op : σ.Op) (f : Fin (σ.Arity op) → U) (g : Fin (σ.Arity op) → V),
      (∀ a, R (f a) (g a)) → R (I op f) (J op g))
    (C : Circuit σ n m) (x : Fin n → U) (y : Fin n → V) (hxy : ∀ i, R (x i) (y i)) (j : Fin m) :
    R (C.eval I x j) (C.eval J y j) :=
  C.program.trace_rel R hxy (fun k => hstep (C.program.lines k).op) (C.outputs j)

/-- A monotone depth-indexed predicate holding at depth `0` on all inputs and advancing from depth
`d` to `d + 1` across every operation holds at depth `p.wireDepths w` on every wire `w`. -/
theorem Program.trace_depth_bound (I : Interpretation σ U) (P : ℕ → U → Prop)
    (hmono : ∀ {d₁ d₂ u}, d₁ ≤ d₂ → P d₁ u → P d₂ u)
    (hstep : ∀ (op : σ.Op) (d : ℕ) (f : Fin (σ.Arity op) → U),
      (∀ a, P d (f a)) → P (d + 1) (I op f))
    (p : Program σ n g) (x : Fin n → U) (hx : ∀ i, P 0 (x i)) (w : Wire n g) :
    P (p.wireDepths w) (p.trace I x w) := by
  refine p.wire_induction (P := fun w => P (p.wireDepths w) (p.trace I x w))
    (fun i => by simpa using hx i) (fun k ih => ?_) w
  rw [p.trace_gate]
  have hpos : 0 < p.depths k := p.depths_pos k
  have hgate := hstep (p.lines k).op (p.depths k - 1)
    (fun a => p.trace I x ((p.lines k).wires a)) fun a =>
      hmono (Nat.le_sub_one_of_lt (p.wireDepths_lines_lt k a)) (ih a)
  rwa [Nat.sub_add_cancel hpos] at hgate

/-- A monotone depth-indexed predicate holding at depth `0` on all inputs and advancing from depth
`d` to `d + 1` across every operation holds at depth `C.depth` on every circuit output. -/
theorem Circuit.eval_depth_bound (I : Interpretation σ U) (P : ℕ → U → Prop)
    (hmono : ∀ {d₁ d₂ u}, d₁ ≤ d₂ → P d₁ u → P d₂ u)
    (hstep : ∀ (op : σ.Op) (d : ℕ) (f : Fin (σ.Arity op) → U),
      (∀ a, P d (f a)) → P (d + 1) (I op f))
    (C : Circuit σ n m) (x : Fin n → U) (hx : ∀ i, P 0 (x i)) (j : Fin m) :
    P C.depth (C.eval I x j) :=
  hmono (C.outputDepths_le_depth j) (C.program.trace_depth_bound I P hmono hstep x hx (C.outputs j))

end Cslib.Circuits
