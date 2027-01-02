/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.Encoded.AssignmentTester
import CslibFrontier.Computability.PCP.Encoded.AssignmentTester.Enumeration
import CslibFrontier.Computability.PCP.Encoded.GenericComposition
import CslibFrontier.Computability.PCP.Encoded.SelectedAssignmentTester
import CslibFrontier.Computability.PCP.Encoded.SelectedComposition
import CslibFrontier.Computability.PCP.SelectedComposition
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Encoded PCP assignment tester and composition tests

Executable query and acceptance checks for the Hadamard and selected Hadamard assignment testers,
non-Boolean generic composition with duplicate edges, selected constructive composition, and
polynomial-time certificate inference.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPEncodedComposition

open Cslib Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.HadamardTester Turing.MultiTapeTM

attribute [local instance] HadamardTester.instFinEnumBool Rand.finEnum

private def same : Bool → Bool → Bool := fun a b => a == b

private def coins : Rand Bool :=
  ((0, 0), (0, 0), (0, 0, 0, 0, 0),
    (fun e => decide (e = .inl ((0, false), (1, true))), 0), (0, id, 0))

/-! ### Hadamard assignment tester -/

example : Encoded.HadamardTester.compatible same (0, false) (1, false) = true ∧
    Encoded.HadamardTester.compatible same (0, false) (1, true) = false ∧
    Encoded.HadamardTester.compatible same (0, false) (0, true) = false ∧
    Encoded.HadamardTester.compatible (fun _ _ : Bool => false) (0, false) (0, false) = false ∧
    Encoded.HadamardTester.equationCoeff same (.inl ((0, false), (1, true)))
      ((0, false), (1, true)) = true ∧
    Encoded.HadamardTester.equationCoeff same (.inl ((0, false), (1, false)))
      ((0, false), (1, false)) = false ∧
    Encoded.HadamardTester.equationCoeff same (.inr 0) ((0, true), (0, true)) = true ∧
    Encoded.HadamardTester.equationCoeff same (.inr 0) ((0, true), (1, true)) = false := by decide

example : Encoded.HadamardTester.query same coins (.inr (.inr (.inr (.inr 0)))) = .inl (0, id) ∧
    Encoded.HadamardTester.accepts same coins (fun _ => false) = true ∧
    Encoded.HadamardTester.accepts same coins
      (fun i => decide (i = .inr (.inr (.inr (.inr 0))))) = false := by decide

example : Encoded.HadamardTester.accepts same
      ((0, 0), (0, 0), (0, 0, 0, 0, 0), (fun e => decide (e = .inr 0), 0), (0, id, 0))
      (fun _ => false) = false := by decide

example : Encoded.HadamardTester.accepts same coins
    (fun i => honestProof (fun _ => false) (Encoded.HadamardTester.query same coins i)) =
      true := by decide

example : Encoded.HadamardTester.query same coins (.inr (.inr (.inr (.inl 1)))) =
    .inr (.inr (Pi.single ((0, false), (1, true)) true)) := by
  apply congrArg Sum.inr
  apply congrArg Sum.inr
  funext p
  rcases p with ⟨⟨b, a⟩, ⟨b', a'⟩⟩
  fin_cases b <;> fin_cases b' <;> cases a <;> cases a' <;> decide

example : Encoded.HadamardTester.query same coins (.inr (.inr (.inr (.inr 2)))) =
    .inr (.inl (endEmbed 0 id)) := by
  apply congrArg Sum.inr
  apply congrArg Sum.inl
  funext p
  rcases p with ⟨b, a⟩
  fin_cases b <;> cases a <;> decide

-- The constraint is computed from an unbounded word, not fixed with the alphabet.
example : ComputableInPolyTime
    (fun p : List Bool × Rand Bool × Query => Encoded.HadamardTester.query
      (fun a b => p.1.getD (a.toNat + 2 * b.toNat) false) p.2.1 p.2.2)
    (encProd encBits (encProd (encFinEnum (Rand Bool)) (encFinEnum Query)))
    (encFinEnum (HadamardTester.Pos Bool)) := by polytime

example : ComputableInPolyTime
    (fun p : (Bool → Bool → Bool) × Rand Bool × (Query → Bool) =>
      Encoded.HadamardTester.accepts p.1 p.2.1 p.2.2)
    (encProd (encPi (encPi encBool)) (encProd (encFinEnum (Rand Bool)) (encPi encBool)))
    encBool := by polytime

/-! ### Selected Hadamard assignment tester -/

private def selected (branch : Fin 5) := (branch, coins)
private def zeros : Fin 6 → Bool := fun _ => false
private def setBit (i : Fin 6) : Fin 6 → Bool := fun j => if j = i then true else false

example : Encoded.SelectedHadamardTester.accepts same (selected 0) zeros = true ∧
    Encoded.SelectedHadamardTester.accepts same (selected 0) (setBit 2) = false ∧
    Encoded.SelectedHadamardTester.accepts same (selected 1) zeros = true ∧
    Encoded.SelectedHadamardTester.accepts same (selected 1) (setBit 2) = false ∧
    Encoded.SelectedHadamardTester.accepts same (selected 2) zeros = true ∧
    Encoded.SelectedHadamardTester.accepts same (selected 2) (setBit 0) = false ∧
    Encoded.SelectedHadamardTester.accepts same (selected 3) zeros = true ∧
    Encoded.SelectedHadamardTester.accepts same (selected 3) (setBit 1) = false ∧
    Encoded.SelectedHadamardTester.accepts same (selected 3)
      (fun i => if i < 2 then false else true) = true ∧
    Encoded.SelectedHadamardTester.accepts same (selected 4) zeros = true ∧
    Encoded.SelectedHadamardTester.accepts same (selected 4) (setBit 0) = false ∧
    Encoded.SelectedHadamardTester.accepts same (selected 4)
      (fun i => if i < 3 then false else true) = true ∧
    Encoded.SelectedHadamardTester.accepts same (selected 0)
      (fun i => if i < 3 then false else true) = true := by decide

-- Selected equation and input positions match the five-check query layout.
example : Encoded.SelectedHadamardTester.query same (selected 3) 1 =
    Encoded.HadamardTester.query same coins (.inr (.inr (.inr (.inl 1)))) := rfl

example : Encoded.SelectedHadamardTester.query same (selected 4) 0 =
    Encoded.HadamardTester.query same coins (.inr (.inr (.inr (.inr 0)))) := rfl

example : ComputableInPolyTime
    (fun p : (Bool → Bool → Bool) × (Fin 5 × Rand Bool) × (Fin 6 → Bool) =>
      Encoded.SelectedHadamardTester.accepts p.1 p.2.1 p.2.2)
    (encProd (encPi (encPi encBool))
      (encProd (encFinEnum (Fin 5 × Rand Bool)) (encPi encBool))) encBool := by polytime

/-! ### Generic encoded composition (non-Boolean alphabet) -/

private def toyTester : AssignmentTester (Fin 2) Unit (Fin 0) Unit (Fin 2) (Fin 2) where
  test C := {
    query _ i := .inl (i, ())
    Accepts _ answers := C (answers 0) (answers 1)
  }
  encode a _ := a
  auxiliary _ _ p := Fin.elim0 p

private def toyImplementation : AssignmentTester.Implementation
    (Fin 2) Unit (Fin 0) Unit (Fin 2) (Fin 2) where
  query _ _ i := .inl (i, ())
  accepts constraint _ answers := constraint (answers 0) (answers 1)

private theorem toyRealizes : toyImplementation.Realizes toyTester :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => Iff.rfl⟩

private def slotNumber : AssignmentTester.ComposeSlot Unit (Fin 0) Unit ≃ Fin 2 where
  toFun
    | .inl _ => 0
    | .inr (.inl p) => Fin.elim0 p
    | .inr (.inr _) => 1
  invFun i := if i.val = 0 then .inl () else .inr (.inr ())
  left_inv x := by
    rcases x with u | p | u
    · rfl
    · exact Fin.elim0 p
    · rfl
  right_inv i := by fin_cases i <;> rfl

private def duplicateGraph : Graph (Fin 2 → Fin 2 → Bool) :=
  ⟨2, [⟨0, 1, fun _ _ => true⟩, ⟨0, 1, fun _ _ => true⟩]⟩

private def queries : List (Fin 2) := [0, 1]

example : toyImplementation.accepts (fun _ _ : Fin 2 => true) () (fun _ => 0) = true ∧
    toyImplementation.accepts (fun _ _ : Fin 2 => false) () (fun _ => 0) = false := by decide

-- Both stored edge occurrences survive composition, each with both query occurrences.
example : (toyImplementation.compose slotNumber [()] queries duplicateGraph).edges.length = 4 ∧
    (toyImplementation.compose slotNumber [] queries duplicateGraph).edges.length = 0 := by
  simp only [AssignmentTester.Implementation.length_edges_compose]
  decide

example :
    (((toyImplementation.composeTabulated slotNumber [()] queries duplicateGraph).toGraph id)
      ).unsatVal = (toyTester.compose (duplicateGraph.toGraph id)).unsatVal := by
  apply AssignmentTester.Implementation.unsatVal_composeTabulated_eq
    (impl := toyImplementation) (T := toyTester) toyRealizes slotNumber [()] queries duplicateGraph
  · decide
  · decide
  · intro r; simp
  · intro i; fin_cases i <;> simp [queries]

example : ComputableInPolyTime
    (fun g : Graph (Fin 2 → Fin 2 → Bool) =>
      toyImplementation.composeTabulated slotNumber [()] queries g)
    (Graph.encoding (encPi (encPi encBool)))
    (Graph.encoding (encPi (encPi encBool))) := by fun_prop

/-! ### Selected constructive composition -/

private def emptyFin0Graph : Graph (Fin 0 → Fin 0 → Bool) :=
  ⟨2, [⟨0, 1, fun _ _ => false⟩]⟩

example : emptyFin0Graph.composeSelectedEnumerated.vertices = 129 := by decide
example : emptyFin0Graph.composeSelectedEnumerated.edges.length = 240 := by
  rw [Graph.length_edges_composeSelectedEnumerated]
  decide

example : emptyFin0Graph.composeSelectedEnumerated.WellFormed := by
  apply Graph.WellFormed.composeSelectedEnumerated
  simp [Graph.WellFormed, emptyFin0Graph]

section ArbitrarySelected

variable {α Input : Type} [FinEnum α] {input : Input ↪ List Bool}
  {constraints : (α → α → Bool) ↪ List Bool} (graph : Input → Graph (α → α → Bool))
  (hg : ComputableInPolyTime graph input (Graph.encoding constraints))

example : ComputableInPolyTime (fun x => (graph x).composeSelectedEnumerated)
    input (Graph.encoding (encPi (encPi encBool))) := by
  fail_if_success (clear hg; fun_prop)
  fun_prop

example : ComputableInPolyTime
    (fun x => let g := graph x; g.composeSelectedEnumerated)
    input (Graph.encoding (encPi (encPi encBool))) := by polytime

end ArbitrarySelected

end CslibFrontierTests.PCPEncodedComposition
