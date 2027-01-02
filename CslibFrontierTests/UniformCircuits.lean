/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.Fin.VecNotation

/-! Clients of uniform function-family compilation. Input and output widths may vary with the
instance, the constructor is certified, and correctness covers every assignment to live inputs. -/

namespace CslibFrontierTests.UniformCircuits

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Print a circuit for `a ++ reverse x`, where the instance supplies both `a` and the
requested output width. The same truncated circuit distinguishes two live assignments.
The other instances test false padding and the two zero-width boundaries. -/
example : ∃ cs : (p : List Bool × ℕ) → Circuit signature p.1.length p.2,
    ComputableInLogSpace (fun p => (cs p).code) (encProd encBits encUnary) encCode ∧
    List.ofFn ((cs ([true, false], 3)).eval interpretation ![false, true]) =
      [true, false, true] ∧
    List.ofFn ((cs ([true, false], 3)).eval interpretation ![true, false]) =
      [true, false, false] ∧
    List.ofFn ((cs ([false, true], 5)).eval interpretation ![false, true]) =
      [false, true, true, false, false] ∧
    List.ofFn ((cs ([], 2)).eval interpretation Fin.elim0) = [false, false] ∧
    List.ofFn ((cs ([true], 0)).eval interpretation ![false]) = [] ∧
    List.ofFn ((cs ([], 0)).eval interpretation Fin.elim0) = [] := by
  obtain ⟨cs, hcode, hsem⟩ := CircuitValue.exists_logspaceUniformCircuitFamily
    (F := fun p : (List Bool × ℕ) × List Bool => p.1.1 ++ p.2.reverse)
    (ComputableInLogSpace.bitsLength.comp' (ComputableInLogSpace.fst encBits encUnary))
    (ComputableInLogSpace.snd encBits encUnary) (by fun_prop)
  have heval (p : List Bool × ℕ) (x : Fin p.1.length → Bool) :
      (cs p).eval interpretation x =
        fun j => (p.1 ++ (List.ofFn x).reverse).getD j.val false :=
    funext (hsem p x)
  refine ⟨cs, hcode, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [heval] <;> decide

/-- One constructor builds reversal circuits at every instance-dependent input length. -/
theorem reverseFamily :
    ∃ circuits : (a : List Bool) → Circuit signature a.length a.length,
      ComputableInPolyTime (fun a => (circuits a).code) encBits encCode ∧
      ∀ a (x : Fin a.length → Bool) (j : Fin a.length),
        (circuits a).eval interpretation x j = (List.ofFn x).reverse.getD j.val false :=
  CircuitValue.exists_uniformCircuitFamily (F := fun p : List Bool × List Bool => p.2.reverse)
    ComputableInPolyTime.length_bits
    ComputableInPolyTime.length_bits (by fun_prop)

/-- Fixed output width is independent of input width. An empty function output is padded with
false, including at input length zero. -/
theorem paddedFamily :
    ∃ circuits : (a : List Bool) → Circuit signature a.length 3,
      ComputableInPolyTime (fun a => (circuits a).code) encBits encCode ∧
      ∀ a (x : Fin a.length → Bool) (j : Fin 3),
        (circuits a).eval interpretation x j = false := by
  obtain ⟨circuits, hc, he⟩ := CircuitValue.exists_uniformCircuitFamily
    ComputableInPolyTime.length_bits
    (ComputableInPolyTime.const 3)
    (ComputableInPolyTime.const ([] : List Bool)
      (encIn := encProd encBits encBits) (encOut := encBits))
  exact ⟨circuits, hc, fun a x j => by simpa using he a x j⟩

/-- An empty output family is admitted, even for an input type with arbitrarily long encodings. -/
example : ∃ circuits : (a : List Bool) → Circuit signature a.length 0,
    ComputableInPolyTime (fun a => (circuits a).code) encBits encCode := by
  obtain ⟨circuits, hc, _⟩ := CircuitValue.exists_uniformCircuitFamily
    ComputableInPolyTime.length_bits
    (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const ([] : List Bool)
      (encIn := encProd encBits encBits) (encOut := encBits))
  exact ⟨circuits, hc⟩

end CslibFrontierTests.UniformCircuits
