/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.ArgumentBounds
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Rewriting the wires of a circuit in logarithmic space

A binary number in an arbitrary list can be too large to print in unary. In a circuit,
every wire number is bounded by the input count plus the gate count. A printer for the code
already bounds the gate count by a polynomial. With a polynomial bound on the input count
we can pass each wire in unary to a callback, even though the circuit codes use binary numbers.

## Main definitions

* `Cslib.Circuits.Circuit.encBlockGate` and `Cslib.Circuits.Circuit.encBlockCode` use
  unary wire numbers for the intermediate computation.

## Main results

* `Cslib.Circuits.Circuit.computableInLogSpace_mapCodeWires` rewrites all gate arguments
  and output wires, without a fan-in bound.
* `Cslib.Circuits.Circuit.computableInLogSpace_code_pi` prints a varying number of
  single-output blocks on shared inputs. The blocks need not be the same size.

## References

Direct resource bounds using `Cslib.Circuits.Program.code_arguments_lt` and the layout
of `Cslib.Circuits.Circuit.code_pi`.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM ComputableInLogSpace

/-- A gate with its operation followed by a framed list of unary wire numbers. -/
abbrev encBlockGate {Op : Type} (encOp : Op ↪ List Bool) : Op × List ℕ ↪ List Bool :=
  encProd encOp (encList encUnary)

/-- The same gate and output lists as `encCode`, with unary rather than binary wires. -/
abbrev encBlockCode {Op : Type} (encOp : Op ↪ List Bool) :
    List (Op × List ℕ) × List ℕ ↪ List Bool :=
  encProd (encList (encBlockGate encOp)) (encList encUnary)

variable {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ}
  {σ : Signature} {src : σ.Op ↪ List Bool} {c : (a : α) → Circuit σ (n a) (m a)}

private theorem unaryWires {ws : α → List ℕ} {bound : α → ℕ}
    (hw : ComputableInLogSpace ws enc (encList encNat))
    (hb : PolyBounded (fun a => (enc a).length) bound)
    (hle : ∀ a w, w ∈ ws a → w ≤ bound a) :
    ComputableInLogSpace ws enc (encList encUnary) := by
  have input := fst enc encUnary
  have hwire : ComputableInLogSpace (fun p : α × ℕ => (ws p.1).getD p.2 0)
      (encProd enc encUnary) encNat :=
    ((optionGetD 0).comp' ((hw.comp' input).getElem?' (snd enc encUnary))).congr_fun
      fun _ => List.getD_eq_getElem?_getD ..
  have hu := hwire.toUnary_of_polyBounded ((hb.comp (g := Prod.fst) input.polyBounded_length).mono
    fun p => List.getD_le_of_forall_le (hle p.1) p.2)
  exact ((listLength.comp' hw).map_range hu).congr_fun fun a => (List.map_getD_range (ws a) 0).symm

/-- Expand all wires to unary when the input count is polynomially bounded. Neither the
input count nor a polynomial bounding it has to be computed by the printer. -/
theorem computableInLogSpace_code_unaryWires
    (hn : PolyBounded (fun a => (enc a).length) n)
    (hc : ComputableInLogSpace (fun a => (c a).code) enc (encCode src)) :
    ComputableInLogSpace (fun a => (c a).code) enc (encBlockCode src) := by
  have hb := hn.add (listLength.comp' hc.fst').computableInPolyTime.polyBounded
  refine pair ?_ (unaryWires hc.snd' hb ?_)
  · rcases isEmpty_or_nonempty σ.Op with he | h
    · refine (const []).congr_fun fun a => ?_
      have hz : (c a).size = 0 := Nat.eq_zero_of_not_pos fun hp =>
        he.false ((c a).program.lines ⟨0, hp⟩).op
      exact List.length_eq_zero_iff.mp ((length_code_fst (c a)).trans hz)
    obtain ⟨d⟩ := h
    let row (p : α × ℕ) := (c p.1).code.1.getD p.2 (d, [])
    have input := fst enc encUnary
    have hr : ComputableInLogSpace row (encProd enc encUnary) (encGate src) :=
      ((optionGetD (d, [])).comp' ((hc.fst'.comp' input).getElem?' (snd enc encUnary))).congr_fun
        fun _ => List.getD_eq_getElem?_getD ..
    have hargs : ComputableInLogSpace (fun p => (row p).2) (encProd enc encUnary)
        (encList encUnary) := by
      refine unaryWires hr.snd' (hb.comp (g := Prod.fst) input.polyBounded_length) ?_
      intro p w hw
      unfold row at hw
      rcases List.getD_mem_or (c p.1).code.1 p.2 (d, []) with h | h
      · exact ((c p.1).program.code_arguments_lt _ h w hw).le
      · rw [h] at hw
        simp at hw
    exact ((listLength.comp' hc.fst').map_range (pair hr.fst' hargs)).congr_fun fun a =>
      (List.map_getD_range (c a).code.1 (d, [])).symm
  · intro a w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    simpa only [code, Program.length_code] using (Wire.toNat_lt ((c a).outputs j)).le

/-- Rewrite each gate argument and each output of a typed circuit. The callback takes a unary
wire number and returns a binary one. Correctness of the new wiring is a separate question. -/
theorem computableInLogSpace_mapCodeWires (f : α → ℕ → ℕ)
    (hn : PolyBounded (fun a => (enc a).length) n)
    (hc : ComputableInLogSpace (fun a => (c a).code) enc (encCode src))
    (hf : ComputableInLogSpace (fun p : α × ℕ => f p.1 p.2) (encProd enc encUnary) encNat) :
    ComputableInLogSpace (fun a =>
      ((c a).code.1.map (fun g => (g.1, g.2.map (f a))), (c a).code.2.map (f a)))
      enc (encCode src) := by
  have hu := computableInLogSpace_code_unaryWires hn hc
  refine pair (mapWithInput hu.fst' ?_) (mapWithInput hu.snd' hf)
  have hg := snd enc (encBlockGate src)
  exact pair hg.fst' (mapWithInput (f := fun p => f p.1) hg.snd'
    (hf.comp' (pair ((fst enc (encBlockGate src)).comp' (fst _ _)) (snd _ _))))

/-- Print single-output circuits on shared inputs. To shift block `j`, recompute the number
of gates in blocks `0, …, j-1`. Inputs stay in place even in a block with no gates. -/
theorem computableInLogSpace_code_pi {cs : (a : α) → ℕ → Circuit σ (n a) 1}
    (hn : ComputableInLogSpace n enc encUnary) (hm : ComputableInLogSpace m enc encUnary)
    (hc : ComputableInLogSpace (fun p : α × ℕ => (cs p.1 p.2).code)
      (encProd enc encUnary) (encCode src)) :
    ComputableInLogSpace (fun a => (Circuit.pi fun j : Fin (m a) => cs a j.val).code)
      enc (encCode src) := by
  let offset (a : α) (j : ℕ) := ((List.range j).flatMap fun i => (cs a i).code.1).length
  have input := fst enc encUnary
  have hn' := hn.comp' input
  have hoff : ComputableInLogSpace (fun p : α × ℕ => offset p.1 p.2)
      (encProd enc encUnary) encUnary :=
    listLength.comp' ((snd enc encUnary).flatMap_range_of_logSpace
      (hc.fst'.comp' (pair (input.comp' (fst _ _)) (snd _ _))))
  have hshift : ComputableInLogSpace (fun p : α × ℕ =>
      shiftCode (n p.1) (offset p.1 p.2) (cs p.1 p.2).code)
      (encProd enc encUnary) (encCode src) := by
    refine computableInLogSpace_mapCodeWires
      (c := fun p : α × ℕ => cs p.1 p.2)
      (fun p => shiftCodeWire (n p.1) (offset p.1 p.2)) hn'.computableInPolyTime.polyBounded hc ?_
    have block := fst (encProd enc encUnary) encUnary
    have wire := snd (encProd enc encUnary) encUnary
    exact (ite_decide (wire.unaryLt (hn'.comp' block)) wire
      (wire.unaryAdd (hoff.comp' block))).unaryToBinary
  refine (pair (hm.flatMap_range_of_logSpace hshift.fst')
    (hm.flatMap_range_of_logSpace hshift.snd')).congr_fun fun a => ?_
  rw [code_pi, ← List.map_range_eq_ofFn (m a) (fun j => (cs a j).code)]
  induction m a with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, appendCodes_append_singleton,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, appendCode,
      length_appendCodes, List.flatMap_map]
    rw [ih]
    rfl

end Cslib.Circuits.Circuit
