/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Reading circuit value instances in logarithmic space

## Main results

* `Cslib.Complexity.CircuitValueInstance.code_logSpace` extracts the gate and output lists
  without the input count or assignment. Use `fst'` and `snd'` to read the lists separately.
* `Cslib.Complexity.CircuitValueInstance.arity_logSpace` and
  `Cslib.Complexity.CircuitValueInstance.input_logSpace` read the count and assignment.
-/

public section

namespace Cslib.Complexity.CircuitValueInstance

open Circuits.Boolean Turing.MultiTapeTM

private theorem raw_logSpace :
    ComputableInLogSpace
      (fun x : CircuitValueInstance => ((x.arity, x.circuit.code), List.ofFn x.input))
      encCircuitValue (encProd (encProd encUnary encCode) encBits) :=
  .of_eq fun x => (encCircuitValue_apply x).symm

variable {α : Type} {enc : α ↪ List Bool} {x : α → CircuitValueInstance}

/-- Read the input count in unary. -/
@[fun_prop]
theorem arity_logSpace (hx : ComputableInLogSpace x enc encCircuitValue) :
    ComputableInLogSpace (fun a => (x a).arity) enc encUnary :=
  raw_logSpace.fst'.fst'.comp' hx

/-- Keep just the circuit code, with all wire references still in binary. -/
@[fun_prop]
theorem code_logSpace (hx : ComputableInLogSpace x enc encCircuitValue) :
    ComputableInLogSpace (fun a => (x a).circuit.code) enc encCode :=
  raw_logSpace.fst'.snd'.comp' hx

/-- Read the supplied input bits in wire order. -/
@[fun_prop]
theorem input_logSpace (hx : ComputableInLogSpace x enc encCircuitValue) :
    ComputableInLogSpace (fun a => List.ofFn (x a).input) enc encBits :=
  raw_logSpace.snd'.comp' hx

end Cslib.Complexity.CircuitValueInstance
