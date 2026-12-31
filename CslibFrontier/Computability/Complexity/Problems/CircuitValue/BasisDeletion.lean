/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.SimulationLogSpace
import CslibFrontier.Computability.Circuit.Monotone.Encoding
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Circuit value after deleting one operation

Suppose we run out of AND gates. Can we still build a circuit that gives the
same answers? Yes: replace `x AND y` by `NOT (NOT x OR NOT y)`. In words,
both inputs are true exactly when neither is false. Swapping AND and OR handles
the other binary gate. A missing constant is the negation of the opposite constant.
What if NOT is missing? We start from *monotone* circuit value, which already
uses only AND, OR and constants, yet is hard for every problem in `P`.

This gives more than a way to compute the same Boolean function. To transfer
`P`-hardness, the *translation itself* must use only logarithmic work space.
Every source gate gets four consecutive slots, with the result in the last slot.
For example, with two input wires numbered 0 and 1, the first two blocks occupy
wires 2–5 and 6–9. A later reference to the first gate now reads wire 5. The
writer can recompute that address without keeping a table of old and new wires.

Conversely, a polynomial-time decider can evaluate the circuit and scan the whole
gate list for the forbidden operation. These are separate checks: even a circuit
that outputs true can fail the second one.

## Main definitions

* `Cslib.Complexity.CircuitValueWithout`: ordinary circuit value with one fixed
  operation forbidden anywhere in the gate list. The input encoding does not change.

## Main results

* `Cslib.Complexity.CircuitValueWithout.logSpaceComplete`: each of the five choices
  gives a `P`-complete problem under deterministic logspace many-one reductions.
  This says nothing about deleting two operations at once.

## References

Independent formulation using De Morgan's laws and the library's monotone circuit
value hardness theorem (`Cslib.Complexity.MonotoneCircuitValue.logSpaceHard`).
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-- The output must be true and no gate may use `ban`, even if that gate cannot
reach the output. Forbidding a constant gate does not forbid the corresponding
bit in the input assignment. -/
@[expose] def CircuitValueWithout (ban : Op) : Set CircuitValueInstance :=
  {x | x ∈ CircuitValue ∧ ∀ g ∈ x.circuit.code.1, g.1 ≠ ban}

namespace CircuitValueWithout

private theorem mem_P (ban : Op) : CircuitValueWithout ban ∈ P encCircuitValue := by
  have raw : ComputableInPolyTime (fun x : CircuitValueInstance =>
      ((x.arity, x.circuit.code), List.ofFn x.input)) encCircuitValue
      (encProd (encProd encUnary encCode) encBits) := .of_eq fun _ => rfl
  have test : ComputableInPolyTime (fun p : Op × (Op × List ℕ) => decide (p.2.1 ≠ p.1))
      (encProd encOp encGate) encBool := by
    exact (ComputableInPolyTime.of_finite (encIn := encProd encOp encOp)
      (fun q : Op × Op => decide (q.2 ≠ q.1))).comp' (.pair (by fun_prop) (by fun_prop))
  have check := ComputableInPolyTime.allWith test (.const ban) raw.fst'.snd'.fst'
  refine ⟨_, CircuitValue.computableInPolyTime_eval.bool_and' check, fun x => ?_⟩
  simp [CircuitValueWithout, List.all_eq_true]

/-- Fill the first three slots with a legal constant. The last gate can ignore
all three, or negate the third one to produce the missing constant. -/
private def padded {n : ℕ} (b : Bool) (last : Line signature n 3) : Circuit signature n 1 :=
  let fill (k : ℕ) : Line signature n k := ⟨.const b, Fin.elim0⟩
  ⟨.gate (.gate (.gate (.gate .empty (fill 0)) (fill 1)) (fill 2)) last, fun _ => .gate 3⟩

/-- Negate both inputs, combine the results of gates 0 and 1 with the remaining
connective, then negate the result of gate 2. -/
private def deMorgan (useOr : Bool) : Circuit signature 2 1 :=
  let left : Line signature 2 0 := ⟨.not, fun _ => .input 0⟩
  let right : Line signature 2 1 := ⟨.not, fun _ => .input 1⟩
  let combine : Line signature 2 2 :=
    if useOr then ⟨.or, Wire.gate⟩ else ⟨.and, Wire.gate⟩
  let last : Line signature 2 3 := ⟨.not, fun _ => .gate 2⟩
  ⟨.gate (.gate (.gate (.gate .empty left) right) combine) last, fun _ => .gate 3⟩

private def block (ban : Op) : (op : Monotone.Op) → Circuit signature
    (Monotone.signature.Arity op) 1
  | .const b =>
    if ban = .const b then padded (!b) ⟨.not, fun _ => .gate 2⟩
    else padded b ⟨.const b, Fin.elim0⟩
  | .and =>
    if ban = .and then deMorgan true
    else padded (ban == .const false) ⟨.and, Wire.input⟩
  | .or =>
    if ban = .or then deMorgan false
    else padded (ban == .const false) ⟨.or, Wire.input⟩

/-- Check the layout and every gate, including the padding, for the five bans
and four source operations. This is a fixed table, not a bound on circuit size. -/
private theorem block_spec (ban : Op) (op : Monotone.Op) :
    ((block ban op).size = 4 ∧
      ((block ban op).outputs 0).toNat = Monotone.signature.Arity op + 4 - 1) ∧
    ∀ g ∈ (block ban op).program.code, g.1 ≠ ban := by
  rcases ban with (_ | _) | _ | _ | _ <;> rcases op with (_ | _) | _ | _ <;> decide

private theorem block_computes (ban : Op) (op : Monotone.Op) :
    (block ban op).Computes interpretation (single (Monotone.interpretation op)) := by
  intro x
  funext i
  cases op with
  | const b =>
    simp only [block]
    split
    · exact Bool.not_not b
    · rfl
  | and =>
    simp only [block]
    split
    · change (!(!x 0 || !x 1)) = (x 0 && x 1)
      simp
    · rfl
  | or =>
    simp only [block]
    split
    · change (!(!x 0 && !x 1)) = (x 0 || x 1)
      simp
    · rfl

private def translate (ban : Op) (x : MonotoneCircuitValueInstance) : CircuitValueInstance where
  arity := x.arity
  circuit := x.circuit.simulate (block ban)
  input := x.input

private theorem translate_correct (ban : Op) (x : MonotoneCircuitValueInstance) :
    x ∈ MonotoneCircuitValue ↔ translate ban x ∈ CircuitValueWithout ban := by
  have avoids : ∀ g ∈ (x.circuit.simulate (block ban)).code.1, g.1 ≠ ban := by
    rw [Circuit.code_simulate_uniform _ _ (B := 4) (by decide) (fun _ => (block_spec ban _).1)]
    intro g hg
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hg
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hi
    exact (block_spec ban _).2 row hr
  simp only [CircuitValueWithout, Set.mem_ofPred_eq, mem_CircuitValue, translate,
    mem_MonotoneCircuitValue]
  rw [and_iff_left avoids, x.circuit.eval_simulate (block ban) (block_computes ban)]

private theorem translate_logSpace (ban : Op) :
    ComputableInLogSpace (translate ban) encMonotoneCircuitValue encCircuitValue := by
  have raw : ComputableInLogSpace (fun x : MonotoneCircuitValueInstance =>
      (⟨x.arity, x.circuit⟩, List.ofFn x.input)) encMonotoneCircuitValue
      (encProd (Monotone.encCircuit 1) encBits) := by
    apply ComputableInLogSpace.of_eq
    intro x
    rw [encProd_apply, Monotone.encCircuit_apply]
    rfl
  have writer := Circuit.computableInLogSpace_simulate_of_blocks (dst := encOp)
    (fun _ => block ban) raw.fst'
    ((ComputableInLogSpace.of_finite fun op => (block ban op).program.code).comp' (.snd _ _))
    (fun _ => ⟨4, by decide, fun _ => (block_spec ban _).1⟩)
  exact (writer.pair raw.snd').congr fun _ => rfl

/-- Fix any one of AND, OR, NOT, constant true or constant false. Circuit value
with that operation forbidden is `P`-complete on the ordinary instance encoding
under deterministic logspace many-one reductions. -/
theorem logSpaceComplete (ban : Op) :
    LogSpaceComplete @P encCircuitValue (CircuitValueWithout ban) :=
  ⟨mem_P ban, MonotoneCircuitValue.logSpaceHard.trans
    ⟨translate ban, translate_logSpace ban, translate_correct ban⟩⟩

end CircuitValueWithout

end Cslib.Complexity
