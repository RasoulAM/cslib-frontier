/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Layered
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Boolean.Layered.PolyTime
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Predicting a synchronous NAND network

Each bit is replaced by the NAND of two bits of the old row. The same wiring is used
at every tick. A bit reading itself twice alternates forever, so the question is about
one specified time, not eventual stability.

The time is unary: direct simulation takes polynomial time. Conversely, a single row
can evaluate a monotone circuit. At even times the input bits and constant gates have
their original values. Two auxiliary bits per gate prepare either two copies of a NAND
or the negations of the two arguments. Taking their NAND one tick later gives AND or
OR, respectively. Two ticks per gate suffice even though the writer never computes
gate depths.

## Main definitions

* `Cslib.Complexity.NANDPredictionInstance`, `Cslib.Complexity.encNANDPrediction`:
  initial row, one layer of nodes, unary time and binary output position.
* `Cslib.Complexity.NANDPrediction`: valid networks with a true bit at the specified time.

## Main results

* `Cslib.Complexity.NANDPrediction.logSpaceComplete`: prediction is `P`-complete
  under deterministic logarithmic-space many-one reductions.

## References

This is a direct argument for arbitrary wiring, using the library's monotone circuit
value hardness theorem `Cslib.Complexity.MonotoneCircuitValue.logSpaceHard`.
-/

namespace Cslib.Complexity

open Circuits Circuits.Boolean.Layered Turing.MultiTapeTM

public section

/-- A prediction query. Malformed wiring and out-of-range outputs are representable. -/
@[ext]
structure NANDPredictionInstance where
  /-- Cell values at time zero. -/
  initial : List Bool
  /-- The update node for each cell, in cell order, reused at every tick. -/
  wiring : List Node
  /-- Exactly this many simultaneous updates. -/
  ticks : ℕ
  /-- Zero-based position of the bit to read. -/
  output : ℕ

/-- Framed initial bits, framed list of tagged nodes with binary addresses, framed
unary tick count, then the binary output position. -/
enc_structure encNANDPrediction : NANDPredictionInstance where
  initial : encBits,
  wiring : (encList encNode),
  ticks : encUnary,
  output : encNat

/-- Every cell must have one NAND node with both arguments in range, even at time zero.
Repeated arguments, self-loops and cycles are allowed. All nodes read the previous row.
An out-of-range output reads `false`, so it cannot be accepted. -/
@[expose] def NANDPrediction : Set NANDPredictionInstance :=
  {x | x.wiring.length = x.initial.length ∧
    (∀ v ∈ x.wiring, v.Valid x.initial.length ∧ ∃ i j, v = .nand i j) ∧
    ((fun row => evalLayer row x.wiring)^[x.ticks] x.initial).getD x.output false = true}

end

namespace NANDPrediction

/-! ### Checking the description and running the clock -/

private def checkNode (width : ℕ) : Node → Bool
  | .nand i j => decide (i < width) && decide (j < width)
  | _ => false

private theorem checkNode_iff (width : ℕ) (v : Node) :
    checkNode width v = true ↔ v.Valid width ∧ ∃ i j, v = .nand i j := by
  cases v <;> simp [checkNode, Node.Valid]

-- A valid self-loop is read before the first update, not after it.
private example :
    ⟨[true], [.nand 0 0], 0, 0⟩ ∈ NANDPrediction ∧
    ⟨[true], [.nand 0 0], 1, 0⟩ ∉ NANDPrediction := by
  simp only [NANDPrediction, Set.mem_ofPred_eq, ← checkNode_iff]
  decide

-- The second cell reads the old first cell. Updating left to right would give [true, false].
private example : ⟨[false, false], [.nand 1 1, .nand 0 0], 1, 1⟩ ∈ NANDPrediction := by
  simp only [NANDPrediction, Set.mem_ofPred_eq, ← checkNode_iff]
  decide

-- Even a true initial bit cannot bypass the checks, including on an unqueried node.
private example :
    ⟨[true, false], [.nand 0 0, .nand 0 2], 0, 0⟩ ∉ NANDPrediction ∧
    ⟨[true], [.nand 1 0], 0, 0⟩ ∉ NANDPrediction ∧
    ⟨[true], [.copy 0], 0, 0⟩ ∉ NANDPrediction ∧
    ⟨[true], [.const true], 0, 0⟩ ∉ NANDPrediction ∧
    ⟨[true], [], 0, 0⟩ ∉ NANDPrediction ∧
    ⟨[true], [.nand 0 0], 0, 1⟩ ∉ NANDPrediction ∧
    ⟨[false], [.nand 0 0], 1, 1⟩ ∉ NANDPrediction := by
  simp only [NANDPrediction, Set.mem_ofPred_eq, ← checkNode_iff]
  decide

section

open ComputableInPolyTime

private theorem checkNode_polyTime :
    ComputableInPolyTime (fun p : ℕ × Node => checkNode p.1 p.2)
      (encProd encNat encNode) encBool := by
  have code := computableInPolyTime_nodeCode.comp' (.snd encNat encNode)
  have width := fst encNat encNode
  refine ((code.fst'.fst'.bool_and' code.fst'.snd').bool_and'
    ((binary_lt' code.snd'.fst' width).bool_and' (binary_lt' code.snd'.snd' width))).of_enc_eq
      fun ⟨_, v⟩ => ?_
  cases v <;> rfl

private theorem mem_P : NANDPrediction ∈ P encNANDPrediction := by
  have initial := encNANDPrediction_initial_polyTime .id'
  have wiring := encNANDPrediction_wiring_polyTime .id'
  have ticks := encNANDPrediction_ticks_polyTime .id'
  have output := encNANDPrediction_output_polyTime .id'
  have width := length_bits_comp initial
  have count := length_list' wiring
  -- Even on a malformed instance each noninitial row has exactly one bit per node.
  have run : ComputableInPolyTime (fun x : NANDPredictionInstance =>
      (fun row => evalLayer row x.wiring)^[x.ticks] x.initial) encNANDPrediction encBits := by
    refine iterateWith (step := fun layer row => evalLayer row layer) wiring ticks initial
      (computableInPolyTime_evalLayer (.fst _ _) (.snd _ _))
      (width.polyBounded.add count.polyBounded) fun x t _ => ?_
    cases t <;> simp [Function.iterate_succ_apply']
  have n := unary_to_binary.comp' width
  have checked := allWith checkNode_polyTime n wiring
  refine ⟨_, (decide_eq' count width).bool_and'
    (checked.bool_and' (listGetD_binary (encA := encBool) false run output)), fun x => ?_⟩
  simp [NANDPrediction, List.all_eq_true, checkNode_iff]

end

/-! ### A single layer for a monotone circuit -/

variable (x : MonotoneCircuitValueInstance)

/-- Reserve a bank in program order, allowing each cell to use its gate's index and code. -/
private def bank {α : Type} (f : ℕ → Boolean.Op × List ℕ → α) : List α :=
  (List.range x.circuit.size).map fun j => f j (x.gateList[j]?.getD (.const false, []))

/-- A constant gate has no arguments. It keeps its seed at even times by negating itself.
Every other main cell reads the corresponding positions of the two auxiliary banks. -/
private def mainCell (j : ℕ) (gate : Boolean.Op × List ℕ) : Node :=
  if gate.2 = [] then .nand (x.arity + j) (x.arity + j)
  else .nand (x.arity + x.circuit.size + j) (x.arity + x.circuit.size + x.circuit.size + j)

/-- The banks agree for AND; for OR each negates a different operand.
The unused auxiliary cells of a constant read wire zero. -/
private def prepare (k : ℕ) (gate : Boolean.Op × List ℕ) : Node :=
  let arg := fun i : ℕ => gate.2[i]?.getD 0
  if gate.1 = .or then .nand (arg k) (arg k) else .nand (arg 0) (arg 1)

private def seed : List Bool :=
  List.ofFn x.input ++ bank x (fun _ gate => decide (gate.1 = .const true)) ++
    List.replicate (2 * x.circuit.size) false

private def wiring : List Node :=
  (List.range x.arity).map (fun i => Node.nand i i) ++ bank x (mainCell x) ++
    bank x (fun _ => prepare 0) ++ bank x (fun _ => prepare 1)

private def translate : NANDPredictionInstance where
  initial := seed x
  wiring := wiring x
  ticks := 2 * x.circuit.size
  output := (x.circuit.outputs 0).toNat

private theorem gate_code (j : Fin x.circuit.size) :
    x.gateList[j.val]?.getD (.const false, []) =
      (Monotone.toDeMorgan (x.circuit.program.lines j).op,
        List.ofFn fun a => ((x.circuit.program.lines j).wires a).toNat) := by
  have hj := j.isLt.trans_eq x.gateList_length.symm
  rw [List.getElem?_eq_getElem hj, x.getElem_gateList j, Option.getD_some]

private theorem wiring_valid :
    ∀ v ∈ wiring x, v.Valid (seed x).length ∧ ∃ i j, v = .nand i j := by
  intro v hv
  simp only [← checkNode_iff, seed, bank, List.length_append, List.length_ofFn,
    List.length_map, List.length_range, List.length_replicate]
  simp only [wiring, bank, List.mem_append, List.mem_map, List.mem_range] at hv
  rcases hv with ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · simp [checkNode]
    omega
  · unfold mainCell
    split <;> simp [checkNode] <;> omega
  all_goals
    have bound (a : ℕ) : (x.gateList[j]?.getD (.const false, [])).2[a]?.getD 0 <
        x.arity + x.circuit.size + 2 * x.circuit.size := by
      rw [gate_code x ⟨j, hj⟩, ← List.getD_eq_getElem?_getD]
      exact (List.getD_le_of_forall_le
        (List.forall_mem_ofFn_iff.mpr fun _ => (Wire.toNat_lt _).le) a).trans_lt (by omega)
    unfold prepare
    split <;> simp [checkNode, bound]

/-! ### Two ticks per round -/

private def row (r : ℕ) : List Bool :=
  (fun bits => evalLayer bits (wiring x))^[2 * r] (seed x)

private theorem row_succ (r : ℕ) :
    row x (r + 1) = evalLayer (evalLayer (row x r) (wiring x)) (wiring x) := by
  unfold row
  rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Inputs and constant gates both use this feedback loop. -/
private theorem restored (i : ℕ) (h : ∀ bits,
    (evalLayer bits (wiring x)).getD i false = (Node.nand i i).eval bits) (r : ℕ) :
    (row x r).getD i false = (seed x).getD i false := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [row_succ, h, Node.eval, h, Node.eval, ih]
    simp

private theorem read_banks (j : Fin x.circuit.size) (bits : List Bool) :
    let gate := x.gateList[j.val]?.getD (.const false, [])
    let next := evalLayer bits (wiring x)
    next.getD (x.arity + j.val) false = (mainCell x j.val gate).eval bits ∧
    next.getD (x.arity + x.circuit.size + j.val) false = (prepare 0 gate).eval bits ∧
    next.getD (x.arity + x.circuit.size + x.circuit.size + j.val) false =
      (prepare 1 gate).eval bits := by
  simp only [evalLayer, wiring, bank, List.map_append, List.map_map]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.getD_append _ _ _ _ (by simp)]
    exact List.getD_map_range _ _ j.isLt
  · rw [List.getD_append _ _ _ _ (by simp [← Nat.add_assoc]),
      List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel_left]
    exact List.getD_map_range _ _ j.isLt
  · rw [List.getD_append_right _ _ _ _ (by simp [← Nat.add_assoc])]
    simp only [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel_left]
    exact List.getD_map_range _ _ j.isLt

/-- The second tick reads what the two auxiliary cells computed from the start of the round. -/
private theorem row_gate (j : Fin x.circuit.size) (r : ℕ) :
    (row x (r + 1)).getD (x.arity + j.val) false =
      Monotone.interpretation (x.circuit.program.lines j).op fun a =>
        (row x r).getD ((x.circuit.program.lines j).wires a).toNat false := by
  have start : (seed x).getD (x.arity + j.val) false =
      decide ((x.gateList[j.val]?.getD (.const false, [])).1 = .const true) := by
    rw [seed, List.append_assoc, List.getD_append_right _ _ _ _ (by simp),
      List.length_ofFn, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by simp [bank])]
    exact List.getD_map_range _ _ j.isLt
  have main (bits : List Bool) := (read_banks x j bits).1
  obtain ⟨left, right⟩ := (read_banks x j (row x r)).2
  rw [gate_code x j] at start main left right
  generalize x.circuit.program.lines j = line at start main left right ⊢
  rcases line with ⟨op, args⟩
  cases op with
  | const b =>
    rw [restored x (x.arity + j.val) main, start]
    cases b <;> rfl
  | and | or =>
    rw [row_succ, main]
    simp +decide [mainCell, Node.eval, -List.getD_eq_getElem?_getD, left, right, prepare,
      Monotone.interpretation, Bool.not_and]

/-- After `r` rounds every wire of depth at most `r` carries its circuit value. -/
private theorem row_correct (w : Wire x.arity x.circuit.size) (r : ℕ)
    (hw : x.circuit.program.wireDepths w ≤ r) :
    (row x r).getD w.toNat false = x.circuit.program.trace Monotone.interpretation x.input w := by
  induction w using x.circuit.program.wire_induction generalizing r with
  | input i =>
    have self (bits : List Bool) : (evalLayer bits (wiring x)).getD i.val false =
        (Node.nand i.val i.val).eval bits := by
      simp only [evalLayer, wiring, List.map_append, List.map_map, List.append_assoc]
      rw [List.getD_append _ _ _ _ (by simp)]
      exact List.getD_map_range _ _ i.isLt
    rw [Wire.toNat_input, restored x _ self, seed, List.append_assoc,
      List.getD_append _ _ _ _ (by simp), List.getD_ofFn, Program.trace_input]
  | gate j ih =>
    cases r with
    | zero => exact absurd hw (not_le_of_gt (x.circuit.program.depths_pos j))
    | succ r =>
      rw [Wire.toNat_gate, row_gate, Program.trace_gate]
      exact congrArg (Monotone.interpretation (x.circuit.program.lines j).op)
        (funext fun a => ih a r (Nat.le_of_lt_succ
          ((x.circuit.program.wireDepths_lines_lt j a).trans_le hw)))

private theorem translate_correct : x ∈ MonotoneCircuitValue ↔ translate x ∈ NANDPrediction := by
  have len : (wiring x).length = (seed x).length := by
    simp [wiring, seed, bank, two_mul]
  simp only [NANDPrediction, Set.mem_ofPred_eq, translate, mem_MonotoneCircuitValue]
  rw [and_iff_right len, and_iff_right (wiring_valid x)]
  have value := row_correct x (x.circuit.outputs 0) x.circuit.size
    ((x.circuit.outputDepths_le_depth 0).trans x.circuit.depth_le_size)
  exact iff_of_eq (congrArg (· = true) value.symm)

/-! ### Writing the row without evaluating the circuit -/

open ComputableInLogSpace MonotoneCircuitValueInstance

private theorem nand_logSpace {α : Type} {enc : α ↪ List Bool} {i j : α → ℕ}
    (hi : ComputableInLogSpace i enc encNat) (hj : ComputableInLogSpace j enc encNat) :
    ComputableInLogSpace (fun a => Node.nand (i a) (j a)) enc encNode := by
  have tag : ComputableInLogSpace (fun _ : α => (true, true)) enc
      (encProd encBool encBool) := .const _
  exact (tag.pair (hi.pair hj)).congr fun _ => rfl

private theorem translate_logSpace :
    ComputableInLogSpace translate encMonotoneCircuitValue encNANDPrediction := by
  have root : ComputableInLogSpace (fun a => a) encMonotoneCircuitValue
      encMonotoneCircuitValue := .id
  have n := arity_logSpace root
  have g : ComputableInLogSpace (fun a : MonotoneCircuitValueInstance => a.circuit.size)
      encMonotoneCircuitValue encUnary :=
    (listLength.comp' (gateList_logSpace root)).congr_fun fun a => a.gateList_length.symm
  have ticks := unaryMul (.const 2) g
  have source := fst encMonotoneCircuitValue encUnary
  have j := snd encMonotoneCircuitValue encUnary
  have gate := (optionGetD (encOut := Boolean.encGate) (.const false, [])).comp'
    ((gateList_logSpace source).getElem?' j)
  have constants := g.mapToBits_range (equal gate.fst' (.const (Boolean.Op.const true)))
  have initial : ComputableInLogSpace seed encMonotoneCircuitValue encBits :=
    bitsAppend (bitsAppend (input_logSpace root) constants)
      (bitsReplicate ticks (.const false))
  -- Only the offsets are computed in unary. Source arguments are already binary.
  have inputs := n.map_range (nand_logSpace j.unaryToBinary j.unaryToBinary)
  have self := ((n.comp' source).unaryAdd j).unaryToBinary
  have base := (n.comp' source).unaryAdd (g.comp' source)
  have left := (base.unaryAdd j).unaryToBinary
  have right := ((base.unaryAdd (g.comp' source)).unaryAdd j).unaryToBinary
  have main := g.map_range (ite_decide (equal gate.snd' (.const []))
    (nand_logSpace self self) (nand_logSpace left right))
  have arg (k : ℕ) := (optionGetD 0).comp' (gate.snd'.getElem?' (.const k))
  have aux (k : ℕ) := g.map_range (ite_decide (equal gate.fst' (.const .or))
    (nand_logSpace (arg k) (arg k)) (nand_logSpace (arg 0) (arg 1)))
  have nodes : ComputableInLogSpace wiring encMonotoneCircuitValue (encList encNode) :=
    listAppend (listAppend (listAppend inputs main) (aux 0)) (aux 1)
  exact (pair initial (pair nodes (pair ticks (output_logSpace root)))).congr fun _ => rfl

/-- Predicting one bit of a fixed-wiring synchronous NAND network after a unary number
of ticks is `P`-complete under deterministic logarithmic-space many-one reductions. -/
public theorem logSpaceComplete : LogSpaceComplete @P encNANDPrediction NANDPrediction :=
  ⟨mem_P, MonotoneCircuitValue.logSpaceHard.trans
    ⟨translate, translate_logSpace, translate_correct⟩⟩

end NANDPrediction

end Cslib.Complexity
