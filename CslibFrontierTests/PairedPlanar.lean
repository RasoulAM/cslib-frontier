/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedCounting
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedOccurrence
import CslibFrontier.Logics.Propositional.CNF.Compact.ModelCount
import CslibFrontier.Logics.Propositional.CNF.Planar.PairedCrossover
import CslibFrontier.Logics.Propositional.CNF.Planar.PairedWire
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Tests for parsimonious planar paired-wire, crossover, occurrence, and counting compilation

Covers paired-wire directionality and local-agreement failure boundaries, the 4-model paired
crossover template bijection, repeated-literal occurrence capacity, and exact model counts of the
paired planar compiler.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PairedPlanar

open Cslib.Logic.PL

section Wire

open Cslib.Logic.PL.CNF.PairedWire

private def cell (index : ℕ) : Cell ℕ :=
  fun lane => (4 * index + 2 * lane.val, 4 * index + 2 * lane.val + 1)

example :
    gapClauses (cell 0) (cell 1) = [[(1, false), (4, true)], [(6, false), (3, true)]] ∧
    (links ([] : List (Cell ℕ))).length = 0 ∧ (links ([] : List (Cell ℕ))).vars.length = 0 ∧
    (links [cell 0]).length = 0 ∧ (links [cell 0]).vars.length = 0 ∧
    (links [cell 0, cell 1, cell 2]).length = 4 ∧
    (links [cell 0, cell 1, cell 2]).vars.length = 8 ∧
    (links [fun _ => (0, 0), fun _ => (0, 0)]).length = 2 ∧
    (links [fun _ => (0, 0), fun _ => (0, 0)]).vars.length = 4 ∧
    (links [cell 0, cell 1]).eval (fun v => decide (v < 4)) = false ∧
    (links [cell 0, cell 1]).eval (fun v => decide (4 ≤ v)) = false ∧
    (links [cell 0, cell 1]).eval (fun v => v == 4) = true ∧
    ((cell 0 0).1 == 4) ≠ ((cell 1 0).1 == 4) := by
  decide

example (value : Bool) : (links [cell 0, cell 1, cell 2]).eval (fun _ => value) = true :=
  eval_links_of_constant _ value _ (fun _ _ _ => ⟨rfl, rfl⟩)

example : ∀ c ∈ [cell 0, cell 1], c.Agree (fun v => decide (v < 4)) := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> unfold Cell.Agree <;> decide

example (σ : ℕ → Bool) (hcells : ∀ c ∈ [cell 0, cell 1, cell 2], c.Agree σ)
    (hlinks : (links [cell 0, cell 1, cell 2]).eval σ = true) :
    σ (cell 2 1).2 = σ (cell 0 0).1 :=
  (agree_head σ (cell 0) [cell 1, cell 2] hcells hlinks (cell 2) (by simp) 1).2

end Wire

section Crossover

open Cslib.Logic.PL.CNF.PairedCrossover

private def modelsEquivInputs :
    {σ : Variable → Bool // formula.eval σ = true} ≃ Bool × Bool where
  toFun σ := (σ.val (terminal 0 0), σ.val (terminal 2 0))
  invFun ab := ⟨canonicalExtension ab.1 ab.2, eval_canonicalExtension ab.1 ab.2⟩
  left_inv σ := Subtype.ext (eq_canonicalExtension_of_holds σ.property).symm
  right_inv _ := rfl

example : Fintype.card {σ : Variable → Bool // formula.eval σ = true} = 4 := by
  rw [Fintype.card_congr modelsEquivInputs]
  decide

example {σ : Variable → Bool} (h : formula.eval σ = true) :
    σ (terminal 0 1) = σ (terminal 1 0) ∧
      σ (terminal 2 1) = σ (terminal 3 0) :=
  ⟨(terminal_value_of_holds h 0 1).trans (terminal_value_of_holds h 1 0).symm,
    (terminal_value_of_holds h 2 1).trans (terminal_value_of_holds h 3 0).symm⟩

example : formula.eval (canonicalExtension true false) = true ∧
    canonicalExtension true false (terminal 1 1) = true ∧
    canonicalExtension true false (terminal 3 1) = false :=
  ⟨eval_canonicalExtension true false, rfl, rfl⟩

end Crossover

section OccurrenceAndCounting

open Cslib.Complexity.SAT.ParsimoniousPlanar

private def repeated : CNF ℕ := [[(0, true), (0, true), (0, true)]]

private theorem repeated_counts : ∀ v, repeated.vars.count v ≤ 3 := by
  intro v
  by_cases h : 0 = v
  · subst v; decide
  · simp [repeated, CNF.vars, h]

example (v : Variable) (u : ℕ) :
    repeated.vars.count 0 = 3 ∧
    (rawFormula repeated).vars.count v ≤ 3 ∧
    (formula repeated).vars.count u ≤ 3 :=
  ⟨by decide,
    count_vars_rawFormula_le_three (by decide) repeated_counts v,
    count_vars_formula_le_three (by decide) repeated_counts u⟩

example :
    (formula []).modelCount = 1 ∧
    (formula [[]]).modelCount = 0 ∧
    (formula [[(7, true)]]).modelCount = 1 ∧
    (formula [[(7, true), (7, true), (7, true)]]).modelCount = 1 ∧
    (formula [[(7, true), (7, false)]]).modelCount = 2 ∧
    (formula [[(0, true)], [(0, false)]]).modelCount = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [modelCount_formula _ (by simp) (by simp [CNF.vars])]; decide
  · rw [modelCount_formula _ (by simp) (by simp [CNF.vars])]; decide
  · rw [modelCount_formula _ (by simp) (fun _ => List.count_le_length.trans (by decide))]; decide
  · rw [modelCount_formula _ (by simp) (fun _ => List.count_le_length.trans (by decide))]; decide
  · rw [modelCount_formula _ (by simp) (fun _ => List.count_le_length.trans (by decide))]; decide
  · rw [modelCount_formula _ (by simp) (fun _ => List.count_le_length.trans (by decide))]; decide

private def crossedSource : CNF ℕ :=
  [[(0, true), (1, true)], [(1, false), (0, true)]]

private theorem crossed_width : ∀ c ∈ crossedSource, c.length ≤ 3 := by decide

private theorem crossed_count : ∀ v, crossedSource.vars.count v ≤ 3 := by
  intro v
  by_cases h0 : v = 0
  · subst v; decide
  by_cases h1 : v = 1
  · subst v; decide
  simp [crossedSource, CNF.vars, Ne.symm h0, Ne.symm h1]

example :
    crossingSites crossedSource ≠ [] ∧
    (formula crossedSource).modelCount = 2 ∧
    (rawFormula crossedSource).modelCount = 2 ∧
    (∀ (σ τ : Variable → Bool),
      (rawFormula crossedSource).eval σ = true →
      (rawFormula crossedSource).eval τ = true →
      (∀ v ∈ crossedSource.vars, sourceValue crossedSource σ v = sourceValue crossedSource τ v) →
      ∀ v ∈ (rawFormula crossedSource).vars, σ v = τ v) ∧
    (CNF.compact [[(7, true), (7, false)], [(1000000, true)]]).modelCount = 2 ∧
    (CNF.compact ([] : CNF Empty)).modelCount = 1 := by
  refine ⟨by decide +kernel, ?_, ?_,
    fun _ _ hσ hτ he => raw_assignments_agree crossed_width crossed_count hσ hτ he, ?_, ?_⟩
  · rw [modelCount_formula _ crossed_width crossed_count]; decide
  · rw [modelCount_rawFormula _ crossed_width crossed_count]; decide
  · rw [CNF.modelCount_compact]; decide
  · rw [CNF.modelCount_compact]; decide

end OccurrenceAndCounting

end CslibFrontierTests.PairedPlanar
