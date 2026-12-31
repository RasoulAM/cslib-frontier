/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.ArgumentBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.LogSpace

/-!
# Writing a gate-by-gate circuit simulation in logarithmic space

If every replacement has `B > 0` gates and returns the last one, the output of source
gate `i` is always wire `n + (i + 1) * B - 1`, where `n` is the input count. Thus a
writer need not remember the new address of every gate. It can compute each address
again whenever a later gate asks for it. It reads one source gate, writes its replacement
with the new wire numbers, and finally rewrites the output list. An output that directly
selects an input keeps its original number.

The writer finds `B` by counting the gates in the first replacement. If there is
no first gate, all outputs select inputs, so the choice of `B` is immaterial.
A compiler for unbounded fan-in gates can generate blocks whose size depends on
the source circuit. A compiler for a fixed finite basis can instead keep a table
of replacements in its finite control.

## Main definitions

* `Cslib.Circuits.Circuit.encBlockGate` encodes local wire indices in unary while a
  replacement is being generated. The source and result still use binary wire indices.

## Main results

* `Cslib.Circuits.Circuit.computableInLogSpace_simulate_of_blocks`: a logspace generator
  for local blocks gives a logspace generator for the connected circuit. The block size
  may vary from one input to the next but must be uniform within each circuit.

## References

This is a resource bound for `Cslib.Circuits.Circuit.code_simulate_uniform`. It concerns
writing the circuit, independently of the separate semantic condition in
`Cslib.Circuits.Circuit.eval_simulate`.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM ComputableInLogSpace

/-- A gate in a replacement template: `encProd` pairs the operation with a framed
list of unary local wire numbers. The finished circuit uses binary addresses (`encGate`). -/
abbrev encBlockGate {Op : Type} (encOp : Op ↪ List Bool) : Op × List ℕ ↪ List Bool :=
  encProd encOp (encList encUnary)

variable {σ τ : Signature} {m : ℕ} {src : σ.Op ↪ List Bool} {dst : τ.Op ↪ List Bool}
  {α : Type} {enc : α ↪ List Bool} {c : α → Σ n, Circuit σ n m} {i w B : α → ℕ}

private theorem readCode (hc : ComputableInLogSpace c enc (encCircuit src m)) :
    ComputableInLogSpace (fun a => ((c a).1, (c a).2.code)) enc
      (encProd encUnary (encCode src)) :=
  hc.congr fun _ => rfl

/-- The source encoding uses binary references. Expanding one to unary is safe here
because the encoding already pays for every input and every gate. -/
private theorem readWire (hc : ComputableInLogSpace c enc (encCircuit src m))
    (hw : ComputableInLogSpace w enc encNat)
    (hle : ∀ a, w a ≤ (c a).1 + (c a).2.size) :
    ComputableInLogSpace w enc encUnary := by
  apply hw.toUnary_of_polyBounded
  exact (hc.polyBounded_length.add hc.polyBounded_length).mono fun a =>
    (hle a).trans (Nat.add_le_add (le_length_encCircuit src _) (size_le_length_encCircuit src _))

private def sourceRow (d : σ.Op) (s : Σ n, Circuit σ n m) (j : ℕ) :=
  s.2.code.1.getD j (d, [])

private theorem argument_le (d : σ.Op) (s : Σ n, Circuit σ n m) (j k : ℕ) :
    (sourceRow d s j).2.getD k 0 ≤ s.1 + s.2.size := by
  unfold sourceRow
  rcases List.getD_mem_or s.2.code.1 j (d, []) with h | h
  · apply List.getD_le_of_forall_le
    intro v hv
    simpa only [Program.length_code] using (s.2.program.code_arguments_lt _ h v hv).le
  · rw [h]
    simp

private theorem readRow (d : σ.Op) (hc : ComputableInLogSpace c enc (encCircuit src m))
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => sourceRow d (c a) (i a)) enc (encGate src) :=
  ((optionGetD (d, [])).comp' (getElem?' (readCode hc).snd'.fst' hi)).congr_fun fun _ =>
    List.getD_eq_getElem?_getD ..

private theorem writeBlock (d : σ.Op) {rows : α → List (τ.Op × List ℕ)}
    (hc : ComputableInLogSpace c enc (encCircuit src m))
    (hi : ComputableInLogSpace i enc encUnary) (hb : ComputableInLogSpace B enc encUnary)
    (hr : ComputableInLogSpace rows enc (encList (encBlockGate dst))) :
    ComputableInLogSpace (fun a =>
      relocateBlock (c a).1 (B a) (i a) (sourceRow d (c a) (i a)).2 (rows a))
      enc (encList (encGate dst)) := by
  unfold relocateBlock
  refine mapWithInput hr (pair (by logspace) (mapWithInput (by logspace) ?_))
  have input := (fst enc (encBlockGate dst)).comp' (fst _ encUnary)
  have port := snd (encProd enc (encBlockGate dst)) encUnary
  have hn := (readCode hc).fst'.comp' input
  have hindex := hi.comp' input
  have hsize := hb.comp' input
  have args := (readRow d (hc.comp' input) hindex).snd'
  have arity := listLength.comp' args
  have href := readWire (hc.comp' input)
    (((optionGetD 0).comp' (getElem?' args port)).congr_fun fun _ =>
      List.getD_eq_getElem?_getD ..) fun _ => argument_le ..
  apply unaryToBinary
  logspace [simulateWireNumber]

private theorem writeOutputs (hb : ComputableInLogSpace B enc encUnary)
    (hc : ComputableInLogSpace c enc (encCircuit src m)) :
    ComputableInLogSpace (fun a => (c a).2.code.2.map (simulateWireNumber (c a).1 (B a)))
      enc (encList encNat) := by
  have hn := (readCode hc).fst'
  have ho := (readCode hc).snd'.snd'
  have hw : ComputableInLogSpace (fun p : α × ℕ => (c p.1).2.code.2.getD p.2 0)
      (encProd enc encUnary) encUnary := by
    refine readWire (hc.comp' (fst _ _)) (((optionGetD 0).comp'
      (getElem?' (ho.comp' (fst _ _)) (snd _ _))).congr_fun fun _ =>
        List.getD_eq_getElem?_getD ..) ?_
    intro p
    simp only [code, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split
    · exact (Wire.toNat_lt _).le
    · exact Nat.zero_le _
  have hout : ComputableInLogSpace (fun p : α × ℕ =>
      simulateWireNumber (c p.1).1 (B p.1) ((c p.1).2.code.2.getD p.2 0))
      (encProd enc encUnary) encNat := by
    apply unaryToBinary
    have hn' := hn.comp' (fst enc encUnary)
    have hb' := hb.comp' (fst enc encUnary)
    logspace [simulateWireNumber]
  refine ((listLength.comp' ho).map_range hout).congr_fun fun a => ?_
  simpa only [List.map_map, Function.comp_def] using congrArg
    (List.map (simulateWireNumber (c a).1 (B a))) (List.map_getD_range (c a).2.code.2 0).symm

/-- Given a generator for local gate replacements, connect them in logarithmic space.
The generator sees the input and the operation, not the global addresses. Its blocks
must have a common positive size and return the last gate for operations actually used
on this input. The size need not be supplied to the writer. No finiteness or semantic
assumption on the basis is needed. -/
theorem computableInLogSpace_simulate_of_blocks
    (impl : α → ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (hc : ComputableInLogSpace c enc (encCircuit src m))
    (blocks : ComputableInLogSpace (fun p : α × σ.Op => (impl p.1 p.2).program.code)
      (encProd enc src) (encList (encBlockGate dst)))
    (layout : ∀ a, ∃ k > 0, ∀ j : Fin (c a).2.size, let op := ((c a).2.program.lines j).op
      (impl a op).size = k ∧ ((impl a op).outputs 0).toNat = σ.Arity op + k - 1) :
    ComputableInLogSpace (fun a => ⟨(c a).1, (c a).2.simulate (impl a)⟩)
      enc (encCircuit dst m) := by
  choose k hk h using layout
  let width (a : α) := if 0 < (c a).2.size then k a else 1
  have hb : ComputableInLogSpace width enc encUnary := by
    have sizes := mapWithInput (f := fun a g => (impl a g.1).program.code.length)
      (readCode hc).snd'.fst' (listLength.comp' (blocks.comp' (pair (fst _ _) (snd _ _).fst')))
    refine ((listHeadD 1).comp' sizes).congr_fun fun a => ?_
    simp only [width, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_map,
      code, Program.code_eq_ofFn_lines, List.getElem?_ofFn, List.length_ofFn]
    split
    · rename_i hj
      exact (h a ⟨0, hj⟩).1.symm
    · rfl
  have pos (a : α) : 0 < width a := by
    unfold width
    split <;> [exact hk a; decide]
  have spec (a : α) := code_simulate_uniform (c a).2 (impl a) (pos a) (fun j => by
    rw [show width a = k a from ite_eq_left (Nat.zero_lt_of_lt j.isLt)]
    exact h a j)
  suffices rows : ComputableInLogSpace (fun a => ((c a).2.simulate (impl a)).code.1)
      enc (encList (encGate dst)) by
    refine (pair (readCode hc).fst' (pair rows (writeOutputs hb hc))).congr fun a => ?_
    rw [encCircuit_apply, spec a]
  cases isEmpty_or_nonempty σ.Op with
  | inl he =>
    refine (const []).congr_fun fun a => ?_
    rw [spec a]
    have hzero : (c a).2.size = 0 := Nat.eq_zero_of_not_pos fun hp =>
      he.false ((c a).2.program.lines ⟨0, hp⟩).op
    simp [List.finRange_eq_nil_iff.mpr hzero]
  | inr hd =>
    obtain ⟨d⟩ := hd
    have count := listLength.comp' (readCode hc).snd'.fst'
    have input := fst enc encUnary
    have row := readRow d (hc.comp' input) (snd enc encUnary)
    have body := writeBlock d (hc.comp' input) (snd enc encUnary) (hb.comp' input)
      (blocks.comp' (pair input row.fst'))
    refine (count.flatMap_range_of_logSpace body).congr_fun fun a => ?_
    rw [spec a, length_code_fst, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    dsimp only
    congr 1
    funext j
    have hrow : sourceRow d (c a) j = ((c a).2.program.lines j).code :=
      (c a).2.program.getD_code j _
    rw [hrow, relocateBlock, Line.length_code_snd]
    rfl

end Cslib.Circuits.Circuit
