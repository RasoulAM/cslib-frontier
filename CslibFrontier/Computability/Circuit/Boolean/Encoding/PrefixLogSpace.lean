/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.RewireLogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary

/-!
# Printing a circuit with a hardwired prefix

## Main results

* `Cslib.Circuits.Boolean.computableInLogSpace_code_prefixCircuit` hardwires a prefix
  supplied by a logarithmic-space computation. The remaining inputs are still free.

## References

Direct resource bound for `Cslib.Circuits.Boolean.code_prefixCircuit`. The writer looks up
one prefix bit at a time and routes all its uses to one of the two shared constant gates.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInLogSpace

/-- Hardwire a computed prefix in logarithmic space. The live input count is supplied in
unary, while both the original and hardwired codes use binary wire numbers. -/
theorem computableInLogSpace_code_prefixCircuit {α : Type} {enc : α ↪ List Bool}
    {r : α → List Bool} {n m : α → ℕ}
    {c : (a : α) → Circuit signature ((r a).length + n a) (m a)}
    (hr : ComputableInLogSpace r enc encBits) (hn : ComputableInLogSpace n enc encUnary)
    (hc : ComputableInLogSpace (fun a => (c a).code) enc encCode) :
    ComputableInLogSpace (fun a => (prefixCircuit (r a) (c a)).code) enc encCode := by
  have hw : ComputableInLogSpace (fun p : α × ℕ => prefixWire (r p.1) (n p.1) p.2)
      (encProd enc encUnary) encNat := by
    have input := fst enc encUnary
    have wire := snd enc encUnary
    have word := hr.comp' input
    have len := bitsLength.comp' word
    have live := hn.comp' input
    have bit : ComputableInLogSpace (fun p : α × ℕ => (r p.1).getD p.2 false)
        (encProd enc encUnary) encBool :=
      ((bitsHeadD false).comp' (word.bitsDrop' wire)).congr_fun fun _ => by
        rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    exact unaryToBinary (ite_decide (wire.unaryLt len)
      (live.unaryAdd (ComputableInLogSpace.ite bit (.const 1) (.const 0)))
      (ite_decide (wire.unaryLt (len.unaryAdd live)) (wire.unarySub len)
        ((live.unaryAdd (.const 2)).unaryAdd (wire.unarySub (len.unaryAdd live)))))
  have mapped := Circuit.computableInLogSpace_mapCodeWires (σ := signature) (src := encOp)
    (enc := enc) (n := fun a => (r a).length + n a) (m := m) (c := c)
    (fun a => prefixWire (r a) (n a))
    ((bitsLength.comp' hr).unaryAdd hn).computableInPolyTime.polyBounded hc hw
  simp only [code_prefixCircuit, prefixCode]
  exact pair (listAppend (const [(Op.const false, []), (.const true, [])]) mapped.fst') mapped.snd'

end Cslib.Circuits.Boolean
