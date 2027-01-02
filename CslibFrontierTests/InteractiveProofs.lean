/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.IP.GraphNonIsomorphism
import CslibFrontier.Computability.Complexity.Classes.IP.PSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! Interactive proofs: concrete graphs, honest and cheating provers, and polynomial-space
game-tree evaluation checks. -/

namespace CslibFrontierTests.InteractiveProofs

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Concrete graphs and `GraphIsomorphism` verifier -/

private def path : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩
private def triangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩
private def path' : Graph := ⟨[7, 5, 9, 5], [(9, 5), (5, 7), (7, 100)]⟩

-- Repeated vertex entries drop duplicates in first-occurrence order; edges to undeclared vertices
-- do not affect graph isomorphism; empty vs singleton and path vs triangle are non-isomorphic.
example : path'.distinctVertices = [7, 5, 9] := by decide

example : (⟨⟨[1, 1], []⟩, ⟨[1], []⟩⟩ : GraphIsomorphismInstance) ∈ GraphIsomorphism := by
  rw [mem_GraphIsomorphism_iff]; decide

example : (⟨path, path'⟩ : GraphIsomorphismInstance) ∈ GraphIsomorphism := by
  rw [mem_GraphIsomorphism_iff]; decide

theorem path_triangle : (⟨path, triangle⟩ : GraphIsomorphismInstance) ∈ GraphNonIsomorphism := by
  rw [GraphNonIsomorphism, Set.mem_compl_iff, mem_GraphIsomorphism_iff]; decide

example : (⟨⟨[], []⟩, ⟨[3], []⟩⟩ : GraphIsomorphismInstance) ∈ GraphNonIsomorphism := by
  rw [GraphNonIsomorphism, Set.mem_compl_iff, mem_GraphIsomorphism_iff]; decide

-- `fun_prop` for `GraphIsomorphismInstance` projections and constructor.
example : ComputableInPolyTime (fun x : GraphIsomorphismInstance => x.first)
    encGraphIsomorphism encGraph := by fun_prop

example : ComputableInPolyTime (fun x : GraphIsomorphismInstance => x.second)
    encGraphIsomorphism encGraph := by fun_prop

example :
    ComputableInPolyTime (fun p : Graph × Graph => (⟨p.1, p.2⟩ : GraphIsomorphismInstance))
      (encProd encGraph encGraph) encGraphIsomorphism := by fun_prop

-- Valid certificate accepted; edge-breaking, duplicate-vertex, and wrong-size ones rejected.
example : GraphIsomorphism.verifier (⟨path, path'⟩,
    [false, false, false, false, true, false, false, false, true, true, false, false]) = true ∧
    GraphIsomorphism.verifier (⟨path, path'⟩,
      [true, false, false, false, false, false, false, false, true, true, false, false]) = false ∧
    GraphIsomorphism.verifier (⟨path, path'⟩,
      [false, false, false, false, false, false, false, false, true, true, false, false]) = false ∧
    GraphIsomorphism.verifier (⟨⟨[1, 2], []⟩, ⟨[1], []⟩⟩, []) = false := by
  decide

/-! ### Cheating prover sharpness and repetition boundaries -/

private noncomputable def alwaysSecond : Prover Unit := Prover.const [true]

private theorem guessProb_alwaysSecond (m : List Bool) (b : Bool) :
    alwaysSecond.guessProb alwaysSecond.init m b = if b = true then 1 else 0 := by
  cases b <;> simp [Prover.guessProb, alwaysSecond, Prover.const, Prover.stateless, StateT.run]

private theorem acceptProb_guessingRound_alwaysSecond (message : Bool → ProbComp (List Bool)) :
    acceptProb (guessingRound message) alwaysSecond = 1 / 2 := by
  simp only [acceptProb_guessingRound, guessProb_alwaysSecond, Bool.false_eq_true, ↓reduceIte,
    mul_zero, tsum_zero, zero_add, mul_one, PMF.tsum_coe]

-- Naming the second graph wins exactly half of every guessing round, attaining the `1 / 2` bound.
theorem acceptProb_round_alwaysSecond (x : GraphIsomorphismInstance) :
    acceptProb (GraphNonIsomorphism.round x) alwaysSecond = 1 / 2 :=
  acceptProb_guessingRound_alwaysSecond _

example (P : Prover Unit) :
    acceptProb (guessingRound fun _ => pure [true]) P ≤ 1 / 2 ∧
    acceptProb (guessingRound fun _ => pure [true]) alwaysSecond = 1 / 2 :=
  ⟨acceptProb_guessingRound_le_half rfl P, acceptProb_guessingRound_alwaysSecond _⟩

-- Zero repetitions accept every prover; empty certificate accepted when witness length is `0`.
example (round : FunctionOracleComp Unit Bool) (P : Prover Unit) (a : List Bool) :
    acceptProb (sequentialRepeat 0 round) P = 1 ∧
    acceptProb (npVerifier encBits 0 (fun _ => true) a) (Prover.const []) = 1 :=
  ⟨by simp [sequentialRepeat, acceptProb], by rw [acceptProb_npVerifier_const (by simp)]; rfl⟩

/-! ### Counter, word coding, and game-tree evaluation (`IP ⊆ PSPACE`) -/

example : BitString.increment [true, true, false] = [false, false, true] ∧
    BitString.increment^[5] [false, false, false] = [true, false, true] ∧
    BitString.increment [true, true] = [false, false] ∧
    BitString.lsbValue [true, false, true] = 5 ∧
    BitString.encodeWord 3 [true] = [false, false, true, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : (List.range (Interaction.codeCount 2)).map (fun i =>
    BitString.decodeWord (BitString.increment^[i] (Interaction.firstCode 2))) =
      [[false, false], [false], [true, false], [], [false, true], [true], [true, true]] := by
  decide

private def treeLeaf : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (i, j) :: _ => 2 * i + j

example : GameTree.value 2 100 0 Nat.succ treeLeaf 1 [] = 5 ∧
    GameTree.value 2 4 0 Nat.succ treeLeaf 1 [] = 4 ∧
    (GameTree.step 1 100 0 Nat.succ (fun i => decide (i = 1)) treeLeaf)^[GameTree.time 2 1]
      ([], none) = ([], some 5) := by
  decide

private def acceptAll : Fin 2 → WordQueryComp Unit Bool := fun _ => pure true

private theorem isBounded_acceptAll : Interaction.IsBounded acceptAll 0 0 where
  rounds r h m hm := by cases h <;> simp [Interaction.outcome, acceptAll] at hm
  message r h m hm := by cases h <;> simp [Interaction.outcome, acceptAll] at hm
  reply r h m y e := by cases h <;> rfl

example (P : Prover Unit) :
    Interaction.value acceptAll 0 0 [] = 2 ∧
      ∑ r, Interaction.acceptFrom P P.init (some (acceptAll r)) ≤ 2 := by
  have hval : Interaction.value acceptAll 0 0 [] = 2 := by
    have h (r : Fin 2) : Interaction.outcome (acceptAll r) [] = .done true := rfl
    simp [Interaction.value, Interaction.accepted, h]
  refine ⟨hval, (Interaction.sum_acceptFrom_le_value isBounded_acceptAll P).trans_eq ?_⟩
  exact_mod_cast hval

end CslibFrontierTests.InteractiveProofs
