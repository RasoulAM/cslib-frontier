/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Arithmetic.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Problems.FiniteSemiringCircuitValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ZMod
import CslibFrontier.Computability.Probabilistic.Sampling.F4

/-! Uniform arithmetic traces, typed agreement, malformed codes and closed circuit value. -/

namespace CslibFrontierTests.ArithmeticCodeEvaluation

open Cslib Cslib.Circuits Turing.MultiTapeTM

private abbrev F := QuadraticAlgebra (ZMod 2) 1 1
private def theta : F := ⟨0, 1⟩
private abbrev eGate := Circuit.encGate (ArithOp.encoding F4.encoding)

-- One certificate takes the entire varying gate list and input as data.
example : ComputableInPolyTime
    (fun p : List F × List (ArithOp F × List ℕ) =>
      evalCode (arithInterpretation F) 0 p.1 p.2)
    (encProd (encList F4.encoding) (encList eGate)) (encList F4.encoding) :=
  Arithmetic.computableInPolyTime_evalCode (.fst _ _) (.snd _ _)

-- A runtime-length family actually executes all gates, including repeated/shared inputs.
example : ComputableInPolyTime (fun k : ℕ =>
    evalCode (arithInterpretation F) 0 [theta] (List.replicate k (.mul, [0, 0])))
    encUnary (encList F4.encoding) :=
  Arithmetic.computableInPolyTime_evalCode (.const _)
    (ComputableInPolyTime.replicate .id' (.const _))

example (k : ℕ) : evalCode (arithInterpretation F) 0 [theta]
    (List.replicate k (.mul, [0, 0])) = theta :: List.replicate k (theta + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', evalCode_append_singleton, ih]
    have htheta : theta * theta = theta + 1 := by decide
    simp [arithInterpretation, arithInterpretationWith, htheta, List.replicate_succ']

-- The semantic bridge is uniform in the typed program and its input, not a constant circuit.
example {n k : ℕ} (p : Program (arithSignature F) n k) (x : Fin n → F) :
    evalCode (arithInterpretation F) 0 (List.ofFn x) p.code =
      List.ofFn x ++ List.ofFn (p.eval (arithInterpretation F) x) :=
  p.evalCode_code _ _ _

example {n m : ℕ} (c : Circuit (arithSignature F) n m) (x : Fin n → F) (j : Fin m) :
    c.eval (arithInterpretation F) x j =
      (evalCode (arithInterpretation F) 0 (List.ofFn x) c.code.1).getD
        (c.outputs j).toNat 0 :=
  c.eval_eq_getD _ _ _ _

-- Constant, addition and multiplication gates, sharing a previously computed wire.
example : evalCode (arithInterpretation F) 0 [theta]
    [(.mul, [0, 0]), (.add, [1, 0]), (.const theta, []), (.mul, [2, 3])] =
      [theta, theta + 1, 1, theta, theta] := by decide

example : ArithOp.encoding F4.encoding .add ≠ ArithOp.encoding F4.encoding (.const 0) :=
  by decide
example : Program.IsCodeFrom (arithSignature F) 1 0 [(.mul, [0, 0])] := by decide
example : ¬ Program.IsCodeFrom (arithSignature F) 1 0 [(.mul, [0])] := by decide
example : ¬ Program.IsCodeFrom (arithSignature F) 1 0 [(.add, [2 ^ 100, 0])] := by decide

-- A huge binary index reads the default without allocating that many wire slots.
example : evalCode (arithInterpretation F) 0 [theta]
    [(.add, [2 ^ 100, 0])] = [theta, theta] := by decide
example : evalCode (arithInterpretation F) 0 [theta] [(.mul, [0])] = [theta, 0] := by decide
example : evalCode (arithInterpretation F) 0 [theta]
    [(.mul, [0, 0, 2 ^ 100])] = [theta, theta + 1] := by decide
example : evalCode (arithInterpretation F) 0 [] [] = [] := rfl
example : evalCode (arithInterpretation F) 0 [] [(.const theta, [2 ^ 100])] = [theta] := by decide

-- Binary output lookup is charged by its encoding length even beyond the trace.
example : ComputableInPolyTime
    (fun p : (List F × List (ArithOp F × List ℕ)) × ℕ =>
      (evalCode (arithInterpretation F) 0 p.1.1 p.1.2).getD p.2 0)
    (encProd (encProd (encList F4.encoding) (encList eGate)) encNat) F4.encoding :=
  Arithmetic.computableInPolyTime_evalOutput ((ComputableInPolyTime.fst _ _).fst')
    ((ComputableInPolyTime.fst _ _).snd') (.snd _ _)

-- Existing Boolean clients retain the same publicly available generic evaluator and law.
example (x : Fin 1 → Bool) (c : Circuit Boolean.signature 1 1) :
    c.eval Boolean.interpretation x 0 =
      (evalCode Boolean.interpretation false (List.ofFn x) c.code.1).getD
        (c.outputs 0).toNat false := c.eval_eq_getD _ _ _ _

open Cslib.Complexity

-- A repeated input to addition, an unused last gate and two targets for the same output.
example :
    let p := (Program.empty : Program (arithSignature (ZMod 3)) 0 0).gate ⟨.const 1, Fin.elim0⟩
    let c : Circuit (arithSignature (ZMod 3)) 0 1 :=
      ⟨(p.gate ⟨.add, fun _ => .gate 0⟩).gate ⟨.const 0, Fin.elim0⟩, fun _ => .gate 1⟩
    ⟨c, 2⟩ ∈ FiniteSemiringCircuitValue (ZMod 3) ∧
      ⟨c, 0⟩ ∉ FiniteSemiringCircuitValue (ZMod 3) := by
  simp only [FiniteSemiringCircuitValue, Set.mem_ofPred_eq]
  decide +kernel

example : ¬HasZeroOneSubsemiring (ZMod 1) := by
  rintro ⟨_, _, _, _, _, h, _⟩
  exact h (Subsingleton.elim _ _)

-- Either clear both flags, or keep the left flag for addition and use "left but not right"
-- for multiplication. The unflagged copy of ℤ/3 is the same in both algebras.
@[instance_reducible]
private def flaggedAdd (keep : Bool) : Add (ZMod 3 × Bool) :=
  ⟨fun x y => (x.1 + y.1, keep && x.2)⟩

@[instance_reducible]
private def flaggedMul (keep : Bool) : Mul (ZMod 3 × Bool) :=
  ⟨fun x y => (x.1 * y.1, keep && (x.2 && !y.2))⟩

section Flagged

local instance : Add (ZMod 3 × Bool) := flaggedAdd false
local instance : Mul (ZMod 3 × Bool) := flaggedMul false

example (x y z : ZMod 3 × Bool) : x + y = y + x ∧ x * y * z = x * (y * z) :=
  ⟨Prod.ext (add_comm x.1 y.1) rfl, Prod.ext (mul_assoc x.1 y.1 z.1) rfl⟩

example (e : ZMod 3 × Bool) :
    e + (0, true) ≠ (0, true) ∧ e * (0, true) ≠ (0, true) :=
  ⟨fun h => Bool.false_ne_true (congrArg Prod.snd h),
    fun h => Bool.false_ne_true (congrArg Prod.snd h)⟩

end Flagged

-- The second algebra also loses additive commutativity, multiplicative associativity
-- and absorption by the local zero outside the unflagged copy.
example :
    letI := flaggedAdd true
    letI := flaggedMul true
    let a : ZMod 3 × Bool := (0, true)
    let z : ZMod 3 × Bool := (0, false)
    a + z ≠ z + a ∧ (a * z) * a ≠ a * (z * a) ∧ a * z ≠ z := by
  decide +kernel

example (keep : Bool) :
    letI := flaggedAdd keep
    letI := flaggedMul keep
    LogSpaceComplete @P (encFiniteSemiringCircuitValue (encProd (encZMod 3) encBool))
      (FiniteSemiringCircuitValue (ZMod 3 × Bool)) := by
  let _ := flaggedAdd keep
  let _ := flaggedMul keep
  let _ : AddSemigroup (ZMod 3 × Bool) :=
    { add_assoc := fun x y z => Prod.ext (add_assoc x.1 y.1 z.1) (by cases keep <;> rfl) }
  let _ : LeftDistribClass (ZMod 3 × Bool) :=
    ⟨fun x y z => Prod.ext (mul_add x.1 y.1 z.1) (by cases keep <;> rfl)⟩
  let _ : RightDistribClass (ZMod 3 × Bool) :=
    ⟨fun x y z => Prod.ext (add_mul x.1 y.1 z.1) (by cases keep <;> rfl)⟩
  refine FiniteSemiringCircuitValue.logSpaceComplete (encProd (encZMod 3) encBool) ?_
  have off : (keep && false) = false := by simp
  refine ⟨Set.range (fun x : ZMod 3 => (x, false)), (0, false), (1, false),
    ⟨0, rfl⟩, ⟨1, rfl⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨⟨x + y, Prod.ext rfl off.symm⟩, ⟨x * y, Prod.ext rfl off.symm⟩⟩
  all_goals rintro _ ⟨x, rfl⟩
  · exact Prod.ext (zero_add x) off
  · exact Prod.ext (add_zero x) off
  · exact Prod.ext (one_mul x) off
  · exact Prod.ext (mul_one x) off

end CslibFrontierTests.ArithmeticCodeEvaluation
