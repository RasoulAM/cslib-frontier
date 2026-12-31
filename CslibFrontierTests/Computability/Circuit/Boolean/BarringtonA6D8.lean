/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonA6D8

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.BarringtonA6D8`

Concrete non-vacuous witnesses exercising:
* `a6Dihedral` commutator evaluation across the `(L₀/L₁) × (R₀/R₁)` coset partition;
* `a6And4UnitProg` and `a6And2Or2Or2UnitProg` explicit lengths and concrete evaluations on true
  and false inputs;
* `compileAltNNF` on a concrete constant-free alternating NNF formula (`(x₀ ∨ ¬x₁) ∧ x₂`) with
  checked `IsConstFreeAltNNF`, concrete evaluation, and length bound
  `1000 ^ d * |P| ≤ 2 * 3043 ^ d`;
* `IsBalancedAltNNF` positive read-once depth-`2` witness `(x₀ ∨ ¬x₁) ∧ (x₂ ∨ x₃)` (exact compiled
  length `12`, non-dictator evaluation, and generalized balanced length theorems) together with a
  negative unbalanced witness `¬ IsBalancedAltNNF 2 true sampleAltNNF`;
* `NandFormula` positive compilation witness on `¬(x₀ ∧ x₁)`.
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.BarringtonA6D8

open Cslib Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.BarringtonA6D8
open scoped commutatorElement

/-! ### `A₆` / `D₈` commutator and subgroup witnesses -/

example : ⁅(1 : A6), h0⁆ = 1 ∧ ⁅g0, (1 : A6)⁆ = 1 ∧ ⁅g0, h0⁆ = a6 := by
  refine ⟨?_, ?_, ?_⟩
  · exact a6Dihedral.commutator_eq_one_of_mem_leftZero (Or.inl rfl)
      (Or.inr (Or.inl rfl))
  · exact a6Dihedral.commutator_eq_one_of_mem_rightZero (Or.inl rfl)
      (Or.inl (Or.inl rfl))
  · rw [← a6Dihedral_center]
    exact a6Dihedral.commutator_eq_center_of_mem_leftOne_rightOne (Or.inl rfl) (Or.inl rfl)

/-! ### Explicit `AND₄` and `AND₂(OR₂, OR₂)` unit program witnesses -/

example :
    a6And4UnitProg.toList.length = 12 ∧
    a6And4UnitProg.eval ![true, true, true, true] = a6 ∧
    a6And4UnitProg.eval ![true, false, true, true] = 1 := by
  refine ⟨length_a6And4UnitProg, ?_, ?_⟩
  · rw [computes_a6And4UnitProg]
    decide
  · rw [computes_a6And4UnitProg]
    decide

example :
    a6And2Or2Or2UnitProg.toList.length = 20 ∧
    a6And2Or2Or2UnitProg.eval ![true, false, true, true, true, false] = a6 ∧
    a6And2Or2Or2UnitProg.eval ![true, false, false, true, true, true] = 1 := by
  refine ⟨length_a6And2Or2Or2UnitProg, ?_, ?_⟩
  · rw [computes_a6And2Or2Or2UnitProg]
    decide
  · rw [computes_a6And2Or2Or2UnitProg]
    decide

/-! ### Concrete alternating NNF compilation witness -/

/-- Concrete constant-free alternating NNF formula `(x₀ ∨ ¬x₁) ∧ x₂` on 3 inputs. -/
def sampleAltNNF : Formula signature 3 :=
  ((Formula.input 0).or (Formula.input 1).not).and (Formula.input 2)

/-- `sampleAltNNF` satisfies `IsConstFreeAltNNF`. -/
theorem isConstFreeAltNNF_sampleAltNNF : IsConstFreeAltNNF sampleAltNNF := by
  refine IsConstFreeAltNNF.and (IsConstFreeAltNNF.or (IsConstFreeAltNNF.input 0)
    (IsConstFreeAltNNF.not_input 1) ?_ ?_) (IsConstFreeAltNNF.input 2) ?_ ?_ <;>
  · intro h
    cases h

example :
    (compileAltNNF sampleAltNNF).eval ![true, true, true] = a6 ∧
    (compileAltNNF sampleAltNNF).eval ![false, true, true] = 1 ∧
    1000 ^ sampleAltNNF.depthWith binaryCost * (compileAltNNF sampleAltNNF).toList.length ≤
      2 * 3043 ^ sampleAltNNF.depthWith binaryCost := by
  obtain ⟨_, hcomp, hlen⟩ := compileAltNNF_spec isConstFreeAltNNF_sampleAltNNF
  refine ⟨?_, ?_, hlen⟩
  · have h := hcomp ![true, true, true]
    simpa [sampleAltNNF, Formula.eval_and, Formula.eval_or, Formula.eval_not,
      Formula.eval_input] using h
  · have h := hcomp ![false, true, true]
    simpa [sampleAltNNF, Formula.eval_and, Formula.eval_or, Formula.eval_not,
      Formula.eval_input] using h

/-! ### `{NAND}`-only compilation and depth-1 boundary witness -/

/-- Concrete depth-1 `{NAND}` formula computing `¬(x₀ ∧ x₁)`. -/
def sampleNand : NandFormula 2 :=
  NandFormula.nand (.input 0) (.input 1)

example :
    sampleNand.depth = 1 ∧
    sampleNand.eval ![true, true] = false ∧
    sampleNand.eval ![true, false] = true ∧
    ∃ P : MonoidProgram (Fin 2) Bool A6,
      P.toList ≠ [] ∧ P.Computes a6 sampleNand.eval ∧ 1000 * P.toList.length ≤ 2 * 3043 := by
  obtain ⟨P, hne, hcomp, hlen⟩ :=
    exists_a6_program_of_nandFormula sampleNand isDoubleTransposition_a6
  refine ⟨rfl, rfl, rfl, P, hne, hcomp, ?_⟩
  simpa [sampleNand, NandFormula.depth] using hlen

/-! ### Balanced alternating NNF positive read-once and negative unbalanced witnesses -/

/-- Read-once depth-`2` balanced alternating NNF formula `(x₀ ∨ ¬x₁) ∧ (x₂ ∨ x₃)` on `4` inputs. -/
def readOnceBal2 : Formula signature 4 :=
  ((Formula.input 0).or (Formula.input 1).not).and ((Formula.input 2).or (Formula.input 3))

/-- `readOnceBal2` satisfies `IsBalancedAltNNF 2 true`. -/
theorem isBalancedAltNNF_readOnceBal2 : IsBalancedAltNNF 2 true readOnceBal2 :=
  .and (.or (.input true 0) (.not_input true 1)) (.or (.input true 2) (.input true 3))

/-- Positive read-once witness: `readOnceBal2` compiles to exact length `12`, is genuinely
multi-variable (outputs `a6` on `![false, false, true, false]` where `x₀ = false`, and `1` on
`![true, true, false, false]` where `x₀ = true`), and feeds `length_compileAltNNF_balanced_0_to_5`,
`length_compileAltNNF_balanced_false_eq_true`, and `length_compileAltNNF_balanced_recurrence`. -/
example :
    (compileAltNNF readOnceBal2).toList.length = 12 ∧
    (compileAltNNF readOnceBal2).eval ![false, false, true, false] = a6 ∧
    (compileAltNNF readOnceBal2).eval ![true, true, false, false] = 1 ∧
    (compileAltNNF (balancedAltFormula (n := 4) 2 false)).toList.length =
      (compileAltNNF readOnceBal2).toList.length ∧
    (compileAltNNF (balancedAltFormula (n := 4) 3 true)).toList.length =
      4 * (compileAltNNF (balancedAltFormula (n := 4) 1 true)).toList.length +
        16 * (compileAltNNF (balancedAltFormula (n := 4) 0 false)).toList.length ∧
    (compileAltNNF (balancedAltFormula (n := 4) 5 true)).toList.length = 320 := by
  have hlen := length_compileAltNNF_of_isBalancedAltNNF 2 isBalancedAltNNF_readOnceBal2
  have hcomp := (compileAltNNF_spec isBalancedAltNNF_readOnceBal2.isConstFreeAltNNF).2.1
  have h05 := length_compileAltNNF_balanced_0_to_5
    (isBalancedAltNNF_balancedAltFormula (n := 4) 0 true)
    (isBalancedAltNNF_balancedAltFormula (n := 4) 1 true)
    isBalancedAltNNF_readOnceBal2
    (isBalancedAltNNF_balancedAltFormula (n := 4) 3 true)
    (isBalancedAltNNF_balancedAltFormula (n := 4) 4 true)
    (isBalancedAltNNF_balancedAltFormula (n := 4) 5 true)
  refine ⟨hlen, ?_, ?_,
    length_compileAltNNF_balanced_false_eq_true
      (isBalancedAltNNF_balancedAltFormula (n := 4) 2 false) isBalancedAltNNF_readOnceBal2,
    length_compileAltNNF_balanced_recurrence
      (isBalancedAltNNF_balancedAltFormula (n := 4) 3 true)
      (isBalancedAltNNF_balancedAltFormula (n := 4) 1 true)
      (isBalancedAltNNF_balancedAltFormula (n := 4) 0 false),
    h05.2.2.2.2.2⟩
  · simpa [readOnceBal2, Formula.eval_and, Formula.eval_or, Formula.eval_not,
      Formula.eval_input] using hcomp ![false, false, true, false]
  · simpa [readOnceBal2, Formula.eval_and, Formula.eval_or, Formula.eval_not,
      Formula.eval_input] using hcomp ![true, true, false, false]

/-- Negative regression witness: the unbalanced alternating NNF formula
`sampleAltNNF = (x₀ ∨ ¬x₁) ∧ x₂` is not a depth-`2` balanced alternating NNF formula (its right
child `.input 2` has depth `0`, not `1`). -/
example : ¬ IsBalancedAltNNF 2 true sampleAltNNF := by
  have aux : ∀ {F : Formula signature 3}, IsBalancedAltNNF 2 true F → F ≠ sampleAltNNF := by
    intro F h hEq
    cases h with
    | and _ h₁ =>
      cases h₁ with
      | or _ _ =>
        have harg := congrFun (eq_of_heq (Formula.gate.inj hEq).2) 1
        cases harg
  exact fun h => aux h rfl

end CslibFrontierTests.Computability.Circuit.Boolean.BarringtonA6D8
