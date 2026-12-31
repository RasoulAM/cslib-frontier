/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.PolyTime
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.AndDepthCompleteness
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness

/-! Clients of monotone circuit value: encoded words match the `CircuitValue` encoding of the De
Morgan reading by `rfl`, both answers occur, dual rails preserve negation, empty inputs are
supported, and the generic writer has a concrete zero-chunk instance. The fixed AND-depth
examples distinguish unused gates from unchosen branches and connect the two completeness
results to the open `NL` versus `P` question. -/

set_option linter.privateModule false

namespace CslibFrontierTests.MonotoneCircuitValue

open Cslib Cslib.Complexity Cslib.Circuits Turing Turing.MultiTapeTM

/-- Encoded words of `MonotoneCircuitValueInstance` are unchanged from the `CircuitValue` encoding
of its De Morgan reading. -/
example (x : MonotoneCircuitValueInstance) :
    encMonotoneCircuitValue x =
      encCircuitValue ⟨x.arity, x.circuit.mapOp Monotone.toDeMorgan, x.input⟩ :=
  rfl

example (n : ℕ) (c : Circuit Monotone.signature n 1) (x : BitString n) :
    encMonotoneCircuitValue { arity := n, circuit := c, input := x } =
      encCircuitValue ⟨n, c.mapOp Monotone.toDeMorgan, x⟩ :=
  rfl

/-- Yes- and no-instances with no gates. -/
example :
    { arity := 1, circuit := Circuit.id Monotone.signature 1, input := fun _ => true } ∈
      MonotoneCircuitValue ∧
    { arity := 1, circuit := Circuit.id Monotone.signature 1, input := fun _ => false } ∉
      MonotoneCircuitValue :=
  ⟨rfl, by change false ≠ true; decide⟩

private def notGate : Circuit Boolean.signature 1 1 := Circuit.oneGate .not (fun _ => 0)

/-- The negative input rail implements negation without a monotone NOT gate, doubling the gate
count (`(Monotone.dualRail notGate).size = 2`) and mapping `[]` to `[true]`. -/
example (b : Bool) :
    (Monotone.dualRail notGate).eval Monotone.interpretation
      (Monotone.railBitString fun _ => b) 0 = !b ∧
    (Monotone.dualRail notGate).size = 2 ∧
    Monotone.railBits [] = [true] := by
  refine ⟨?_, (Monotone.size_dualRail notGate).trans rfl, rfl⟩
  rw [Monotone.eval_dualRail]
  rfl

/-- A writer with no chunks or prefix copies the input unchanged. -/
private def copySpec : CircuitValue.WriterSpec where
  countUnit := []
  countEnd := []
  numChunks _ := 0
  chunk _ _ := []
  trailer _ := []
  copyBit b := [b]

example (w : List Bool) : copySpec.machine.run (delimit w) (copySpec.rounds w.length) =
    ⟨(3, w.length, 0), w⟩ := by
  simpa [CircuitValue.WriterSpec.output, copySpec] using copySpec.run_machine w

/-- The generic writer's space hypotheses are realized by this concrete instance. -/
example : ComputableInLogSpace id (encDelimited encBits) encBits := by
  refine copySpec.computableInLogSpace (fun w => by
    simp [CircuitValue.WriterSpec.output, copySpec])
    (ComputableInSpaceWithOutput.budget_const (encB := encNat) 0)
    (ComputableInSpaceWithOutput.budget_const (encB := encBits) [])
    (ComputableInSpaceWithOutput.budget_const (encB := encBits) []) ?_
  change PolynomiallyBounded fun _ : ℕ => 0
  fun_prop

/-- Composing the mutual logspace reductions between `CircuitValue` and `MonotoneCircuitValue`,
reducing `CircuitValueᶜ` via `P`-completeness of `MonotoneCircuitValue`, and collapsing
`CircuitValue` into `L` when `MonotoneCircuitValue ∈ L`. -/
example :
    LogSpaceReducible encCircuitValue encCircuitValue CircuitValue CircuitValue ∧
    PolyTimeReducible encCircuitValue encMonotoneCircuitValue
      CircuitValueᶜ MonotoneCircuitValue :=
  ⟨MonotoneCircuitValue.circuitValue_logSpaceReducible.trans
      MonotoneCircuitValue.logSpaceReducible_circuitValue,
    MonotoneCircuitValue.logSpaceComplete.polyTimeComplete.2 _ _
      (compl_mem_P CircuitValue.mem_P)⟩

example (h : MonotoneCircuitValue ∈ L encMonotoneCircuitValue) :
    CircuitValue ∈ L encCircuitValue :=
  MonotoneCircuitValue.mem_L_iff_forall_P_eq_L.1 h encCircuitValue ▸ CircuitValue.mem_P

open MonotoneCircuitValue

/-- Two gates: `a = x AND y`, then `b = x OR a`. We can also select `x` directly. -/
private def fork (out : Wire 2 2) (x y : Bool) : MonotoneCircuitValueInstance where
  arity := 2
  input := ![x, y]
  circuit := {
    program := .gate (.gate .empty ⟨.and, ![.input 0, .input 1]⟩) ⟨.or, ![.input 0, .gate 0]⟩
    outputs := fun _ => out }

/-- The direct branch makes `b` true, but the unchosen branch still counts toward depth.
Selecting `x` instead makes the very same AND gate irrelevant. -/
example :
    fork (.gate 1) true false ∈ MonotoneCircuitValue ∧
    fork (.gate 1) true false ∉ boundedAndDepth 0 ∧
    fork (.gate 1) true false ∈ boundedAndDepth 1 ∧
    fork (.input 0) true false ∈ boundedAndDepth 0 := by
  simp only [boundedAndDepth, Set.mem_ofPred_eq, mem_MonotoneCircuitValue]
  decide

/-- Meeting the depth bound does not suffice: an AND needs both inputs. -/
example :
    fork (.gate 0) true false ∉ boundedAndDepth 1 ∧
    fork (.gate 0) true true ∈ boundedAndDepth 1 := by
  simp only [boundedAndDepth, Set.mem_ofPred_eq, mem_MonotoneCircuitValue]
  decide

/-- Can a logspace transformation reduce unrestricted evaluation to one fixed bound?
This is equivalent to `NL = P`, not a consequence of either completeness result alone.
The transformation need only preserve the yes/no answer, not the whole Boolean function. -/
example (d : ℕ) :
    LogSpaceReducible encMonotoneCircuitValue encMonotoneCircuitValue
      MonotoneCircuitValue (boundedAndDepth d) ↔
      ∀ {α : Type} (enc : α ↪ List Bool), NL enc = P enc := by
  constructor
  · intro h α enc
    exact Set.Subset.antisymm NL_subset_P
      ((logSpaceHard.trans h).subset_NL (boundedAndDepth_mem_NL d) enc)
  · intro h
    apply (logSpaceComplete_boundedAndDepth d).2
    change MonotoneCircuitValue ∈ NL encMonotoneCircuitValue
    rw [h]
    exact mem_P

end CslibFrontierTests.MonotoneCircuitValue
