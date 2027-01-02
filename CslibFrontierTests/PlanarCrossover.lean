/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
import CslibFrontier.Computability.Complexity.Problems.SAT.Incidence.Degree
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.CrossoverLayout
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedBounds
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedCompile
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedCounting
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedGeometry
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedOccurrence
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.Paths.Occupancy
import CslibFrontier.Logics.Propositional.CNF.ImplicationChain
import CslibFrontier.Logics.Propositional.CNF.ImplicationCycle
import CslibFrontier.Logics.Propositional.CNF.Planar.CrossoverCounting
import CslibFrontier.Logics.Propositional.CSP.Planar.Crossover
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace CslibFrontierTests.PlanarCrossover

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.Crossover

-- The public fixed table keeps the existing cycle constructor's exact clause order.
example (v : Internal) : ring v = CNF.implicationCycle (List.ofFn (SplitVariable.copy v)) := rfl

example (v : Internal) : (ring v).eval (fun _ => true) = true :=
  (eval_ring_iff _ v).2 (fun _ => rfl)

-- A nonconstant local cycle is rejected, independently of which internal variable is split.
example : ∀ v : Internal, (ring v).eval (fun w => match w with
    | .copy _ i => i == 0
    | _ => false) = false := by decide +kernel

-- Opposite signals are equal within each pair; the two pairs remain independent.
example : Extends true true false false := (extends_iff _ _ _ _).2 ⟨rfl, rfl⟩
example : ¬ Extends true false false false := by
  rw [extends_iff]
  decide

-- The moved drawing modules still expose the same fixed geometric data.
example : incidenceRoutes.length = 154 := drawing_sizes.2
example : incidenceRoutes.head? =
    some ⟨0, .aLeft, [(40, 120), (40, 119), (20, 119), (20, 120)]⟩ := rfl
example : Cslib.Complexity.SAT.IncidenceRoute.commonEndpoints clausePosition variablePosition
    ⟨0, .aLeft, [(40, 120), (20, 120)]⟩
    ⟨0, .copy .aInnerLeft 5, [(40, 120), (56, 120)]⟩ = [(40, 120)] := by decide
example (i : Fin 4) : (accessRoute i).length = 2 := rfl

/-!
Concrete clients of the finite Figure 1 gadgets. These do not assert a planar embedding.
-/

open Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Logic.PL.CSP.Crossover

-- Every one of the eight shapes satisfies the actual standardized condition.
example (p q r : Bool) : IsStandardizedInconsistent (standardizedRelation p q r) :=
  (isStandardizedInconsistent_iff _).mpr ⟨p, q, r, rfl⟩

-- Each bit independently controls its declared complementary pair.
example (p q r : Bool) :
    (![false, false, false, true] ∈ standardizedRelation p q r ↔ p = true) ∧
    (![false, false, true, false] ∈ standardizedRelation p q r ↔ q = true) ∧
    (![false, false, true, true] ∈ standardizedRelation p q r ↔ r = true) := by
  cases p <;> cases q <;> cases r <;> decide

example : figureOneARelation (standardizedRelation false false true) = cross :=
  figureOneARelation_standardized false false true

example : figureOneARelation (standardizedRelation true false false) = nearCross :=
  figureOneARelation_standardized true false false

example : figureOneARelation (standardizedRelation false true false) = nearCross :=
  figureOneARelation_standardized false true false

-- The explicitly targeted constructor is directly usable as a NEAR-CROSS gadget.
example : ∃ b, (figureOneAStandardized (standardizedRelation true false false)
    ((isStandardizedInconsistent_iff _).mpr ⟨true, false, false, rfl⟩)).body.eval
      (sem (standardizedRelation true false false))
      (Sum.elim ![false, false, false, true] b) = true := by
  apply (figureOneAStandardized _ _).correct _ |>.mp
  simp [standardizedRelation, cross, nearCross]

example : ![false, true, false, true] ∈ cross := by decide
example : ![false, false, false, true] ∉ cross := by decide
example : ![false, false, false, true] ∈ nearCross := by decide
example : ![true, true, true, false] ∈ nearCross := by decide
example : ![false, true, true, false] ∉ nearCross := by decide

-- A concrete CROSS boundary and its auxiliaries (m,mbar,v2bar) in Figure 1(a).
example : figureOneABody.eval (sem cross)
    (Sum.elim ![false, true, false, true] ![true, false, false]) = true := by decide

-- The extra NEAR-CROSS boundary has an actual witness, rather than only abstract existence.
example : ∃ b, figureOneABody.eval (sem (standardizedRelation true false false))
    (Sum.elim ![false, false, false, true] b) = true := by
  exact ⟨![true, false, true], by decide⟩

example : ¬ ∃ b, figureOneABody.eval (sem cross)
    (Sum.elim ![false, false, false, true] b) = true := by decide

-- A checked PPGadget client uses both the literal body and its correctness field.
example : ∃ b, figureOneB.body.eval nearSem
    (Sum.elim ![false, true, false, true] b) = true :=
  (figureOneB.correct _).mp (by decide)

example : figureOneB.body.eval nearSem
    (Sum.elim ![false, true, false, true] ![false]) = true := by decide

-- Figure 1(b) removes each of the two unwanted NEAR-CROSS tuples.
example : ¬ ∃ b, figureOneB.body.eval nearSem
    (Sum.elim ![false, false, false, true] b) = true := by decide

example : ¬ ∃ b, figureOneB.body.eval nearSem
    (Sum.elim ![true, true, true, false] b) = true := by decide

example : ¬ ∃ b, figureOneB.body.eval nearSem
    (Sum.elim ![false, true, true, false] b) = true := by decide

example : (figureOneA cross).numAux = 3 ∧ (figureOneA cross).body.length = 4 := by decide
example : figureOneB.numAux = 1 ∧ figureOneB.body.length = 2 := by decide
example : validArity arity figureOneABody = true := by decide
example : validArity (fun _ : Unit => 4) figureOneB.body = true := by decide

-- Interpretations reject both undersized and oversized scopes.
example : sem cross .relation [false, false, false] = false := by decide
example : sem cross .relation [false, false, false, false, false] = false := by decide
example : sem cross .disequality [false] = false := by decide
example : sem cross .disequality [false, true, false] = false := by decide
example : nearSem () [false, false, false] = false := by decide
example : nearSem () [false, false, false, false, false] = false := by decide
example : validArity arity [⟨Symbol.relation, ([0, 1, 2] : List ℕ)⟩] = false := by decide

end CslibFrontierTests.PlanarCrossover

namespace CslibFrontierTests.PlanarBounds

open Cslib.Complexity Cslib.Complexity.SAT.ParsimoniousPlanar

-- The same linear grid bounds apply to an ordinary name and a succinct large binary name.
example : gridWidth [[(7, true)]] = 4080 := by decide +kernel
example : gridHeight [[(7, true)]] = 4560 := by decide +kernel
example : gridWidth [[(2 ^ 100, true)]] = 4080 := by decide +kernel
example : gridHeight [[(2 ^ 100, true)]] = 4560 := by decide +kernel

-- A concrete nonempty compiled incidence drawing inhabits the bounded-output predicate.
example : Graph.drawingFits ⟨positions [[(7, true)]], routes [[(7, true)]]⟩ 4080 4560 :=
  drawing_fits [[(7, true)]]

-- An isolated empty clause still has its actual declared clause vertex in the rectangle.
example : positions [[]] = [(1080, 1080)] := by decide +kernel
example : Graph.drawingFits ⟨positions [[]], routes [[]]⟩ 2160 2160 := drawing_fits [[]]

-- Exact costs for the actual nonempty unit-clause output, including its final three-segment route.
example : (routes [[(7, true)]]).length = 637 := by decide +kernel
example : Graph.drawingSegmentCount ⟨positions [[(7, true)]], routes [[(7, true)]]⟩ = 639 :=
  by decide +kernel
example : Graph.drawingWireLength ⟨positions [[(7, true)]], routes [[(7, true)]]⟩ = 28230 :=
  by decide +kernel
example : Graph.drawingWireLength ⟨positions [[(7, false)]], routes [[(7, false)]]⟩ = 28230 :=
  by decide +kernel

end CslibFrontierTests.PlanarBounds

namespace CslibFrontierTests.PlanarCompile

open Cslib.Logic.PL Cslib.Orthogonal Cslib.Complexity
open SAT.ParsimoniousPlanar

-- Degenerate SAT instances and unit-clause compilation without crossing gadgets.
example :
    formula [] = [] ∧
    formula [[]] = [[]] ∧
    crossingSites [[(7, true)]] = [] ∧
    (rawFormula [[(7, true)]]).length = 319 ∧
    (rawFormula [[(7, true)]]).vars.length = 637 ∧
    (rawFormula [[(7, true)]]).eval (fun _ => true) = true := by
  decide +kernel

-- Crossing port signals, access routes, forward/backward link clauses, repeated-literal incidence
-- degrees, and `CNF.implicationChain` evaluations.
example :
    signal [(0, 0)] (0, 0) (-1, 0) 0 =
      ((0, 0), Sum.inr (CNF.PairedCrossover.terminal 0 0)) ∧
    access [] (0, 0) (1, 0) 0 = [(240, 110), (220, 110)] ∧
    (link [] (0, 0) (1, 0) 0).clause =
      [(((0, 0), Sum.inl (1, 0)), false), (((1, 0), Sum.inl (0, 0)), true)] ∧
    (link [] (0, 0) (1, 0) 1).clause =
      [(((1, 0), Sum.inl (0, 1)), false), (((0, 0), Sum.inl (1, 1)), true)] ∧
    (SAT.incidenceGraph [[(5, true), (5, false)]]).incidenceVertices.count 0 = 2 ∧
    (SAT.incidenceGraph [[(5, true), (5, false)]]).incidenceVertices.count 1 = 2 ∧
    (CNF.implicationChain ([0, 1, 2] : List ℕ)).eval (fun _ => true) = true ∧
    (CNF.implicationChain ([0, 1, 2] : List ℕ)).eval (fun i => i == 0) = false := by
  decide

-- A nonempty instance of the actual continuous drawing predicate.
example : Graph.IsPlanarOrthogonalDrawing ⟨[0, 1], [(0, 1)]⟩
    ⟨[(0, 0), (1, 0)], [[(0, 0), (1, 0)]]⟩ := by
  refine ⟨rfl, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    decide
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    decide
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    exact Or.inl ⟨rfl, rfl⟩
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simp [IsOrthogonal, List.consecutivePairs, AxisAligned]
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simp [IsSimple, List.consecutivePairs]
  · intro i hi v hv _
    have : i = 0 := by simpa using hi
    subst i
    simpa using hv
  · intro i hi j hj hij
    have : i = 0 := by simpa using hi
    have : j = 0 := by simpa using hj
    exact (hij (by omega)).elim

end CslibFrontierTests.PlanarCompile

namespace CslibFrontierTests.PlanarCrossoverCounting

/-! Full satisfying assignments correspond bijectively to the two incoming bits, including
after splitting. The model counts below use these structural equivalences, not enumeration. -/

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Crossover

private def modelsEquivInputs :
    {σ : Variable → Bool // formula.eval σ = true} ≃ Bool × Bool where
  toFun σ := (σ.val .aLeft, σ.val .bTop)
  invFun ab := ⟨canonicalExtension ab.1 ab.2, eval_canonicalExtension ab.1 ab.2⟩
  left_inv σ := Subtype.ext (eq_canonicalExtension_of_holds σ.property).symm
  right_inv _ := rfl

private def splitModelsEquivInputs :
    {σ : SplitVariable → Bool // splitFormula.eval σ = true} ≃ Bool × Bool where
  toFun σ := (σ.val .aLeft, σ.val .bTop)
  invFun ab := ⟨canonicalSplitExtension ab.1 ab.2, eval_canonicalSplitExtension ab.1 ab.2⟩
  left_inv σ := Subtype.ext (eq_canonicalSplitExtension_of_holds σ.property).symm
  right_inv _ := rfl

example : Fintype.card {σ : Variable → Bool // formula.eval σ = true} = 4 := by
  rw [Fintype.card_congr modelsEquivInputs]
  decide

example : Fintype.card {σ : SplitVariable → Bool // splitFormula.eval σ = true} = 4 := by
  rw [Fintype.card_congr splitModelsEquivInputs]
  decide

-- The mixed input has a concrete internal value, common to all six copies.
example (i : Fin 6) : canonicalSplitExtension false true (.copy .upperLeft i) = true := rfl

-- Changing a free-looking internal value cannot produce another satisfying full assignment.
example : splitFormula.eval (Function.update (canonicalSplitExtension false true) .center true) =
    false := by
  cases h : splitFormula.eval
      (Function.update (canonicalSplitExtension false true) .center true) with
  | false => rfl
  | true =>
    have heq := eq_canonicalSplitExtension_of_holds h
    have hcenter := congrFun heq .center
    simp [canonicalSplitExtension, canonicalExtension, assignment, SplitVariable.origin] at hcenter

end CslibFrontierTests.PlanarCrossoverCounting

/-! Actual continuous cell geometry and complete compiled drawing regressions. -/

namespace CslibFrontierTests.PlanarGeometry

open Cslib.Logic.PL Cslib.Orthogonal Cslib.Complexity
open SAT.ParsimoniousPlanar
open SAT.PlanarCompile (occurrencePath_nodup pathPorts_nodup pathMidpoints_nodup shared_cellPort)

-- Access and last-literal regularity, wire lengths, route counts, occurrence-path nodup,
-- shared cell ports, and disjoint access supports.
example :
    IsOrthogonal (access [] (-1, -2) (0, -2) 0) ∧
    IsSimple (access [(-1, -2)] (-1, -2) (-1, -3) 1) ∧
    IsSimple (lastLiteral [(-1, -2)] [(-1, -2), (-1, -3)] true).route ∧
    wireLength (access [(-1, -2)] (-1, -2) (-1, -3) 0) = 20 ∧
    wireLength (lastLiteral [] [(-1, -2), (-1, -3)] true).route = 150 ∧
    (∀ r ∈ routes [[(7, true)]], IsOrthogonal r ∧ IsSimple r) ∧
    (routes [[(7, true)]]).length =
      (SAT.incidenceGraph (formula [[(7, true)]])).edges.length ∧
    (occurrencePath [[(7, true)]] ⟨0, 0, (7, true)⟩).Nodup ∧
    cellPort 120 (-1, -2) (side (-1, -2) (0, -2)) =
      cellPort 120 (0, -2) (side (0, -2) (-1, -2)) ∧
    Disjoint (support (access [(0, 0)] (0, 0) (-1, 0) 0))
      (support (access [(0, 0)] (0, 0) (0, 1) 0)) :=
  ⟨access_orthogonal _ _ _ _,
   access_simple _ _ _ _,
   (lastLiteral_route_regular _ _ _ (by decide)).2,
   (access_cost _ _ _ _).1,
   by decide,
   routes_regular _,
   routes_length _,
   occurrencePath_nodup (by decide),
   shared_cellPort (by decide),
   access_disjoint_same_cell _ _ _ _ _ _ (by decide)⟩

private def crossed : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(1, true), (0, true), (2, false)]]

-- Even three repeated incidences between the same original vertices use distinct cell ports,
-- positions, routes, and midpoints; empty clauses, parallel incidences, and `crossed` all yield
-- planar orthogonal drawings.
example :
    ((paths [[(7, true), (7, false), (7, true)]]).flatMap fun r =>
      r.consecutivePairs.flatMap fun e =>
        [(e.1, side e.1 e.2), (e.2, side e.2 e.1)]).Nodup ∧
    (positions [[(7, true), (7, false), (7, true)]]).Nodup ∧
    (routes [[(7, true), (7, false), (7, true)]]).Nodup ∧
    (positions [[], []]).Nodup ∧
    Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph (formula []))
      ⟨positions [], routes []⟩ ∧
    Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph (formula [[], []]))
      ⟨positions [[], []], routes [[], []]⟩ ∧
    Graph.IsPlanarOrthogonalDrawing
      (SAT.incidenceGraph (formula [[(7, true), (7, false), (7, true)]]))
      ⟨positions [[(7, true), (7, false), (7, true)]],
        routes [[(7, true), (7, false), (7, true)]]⟩ ∧
    (10, 42) ∈ crossingSites crossed ∧
    Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph (formula crossed))
      ⟨positions crossed, routes crossed⟩ ∧
    ((paths [[(7, true), (7, false), (7, true)]]).flatMap fun r =>
      r.consecutivePairs.map fun e => cellPort 120 e.1 (side e.1 e.2)).Nodup := by
  have hc3 : ∀ c ∈ ([[(7, true), (7, false), (7, true)]] : CNF ℕ), c.length ≤ 3 := by
    intro c hc; obtain rfl := List.mem_singleton.mp hc; decide
  have hv3 : ∀ v, (CNF.vars [[(7, true), (7, false), (7, true)]]).count v ≤ 3 :=
    fun _ => List.count_le_length.trans (by decide)
  have hc0 : ∀ c ∈ ([[], []] : CNF ℕ), c.length ≤ 3 := by
    intro c hc; have : c = [] := by simpa using hc
    subst c; decide
  have hv0 : ∀ v, (CNF.vars ([[], []] : CNF ℕ)).count v ≤ 3 := by simp [CNF.vars]
  refine ⟨pathPorts_nodup hc3 hv3, positions_nodup hc3 hv3, routes_nodup hc3 hv3,
    positions_nodup hc0 hv0, isPlanarOrthogonalDrawing (by simp) (by simp [CNF.vars]),
    isPlanarOrthogonalDrawing hc0 hv0, isPlanarOrthogonalDrawing hc3 hv3,
    (by decide +kernel), ?_, pathMidpoints_nodup hc3 hv3⟩
  apply isPlanarOrthogonalDrawing
  · intro c hc
    simp only [crossed, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · intro v
    by_cases hv : v ∈ crossed.vars
    · have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by
        simpa [crossed, CNF.vars, or_assoc, or_left_comm, or_comm] using hv
      rcases hv' with rfl | rfl | rfl <;> decide
    · rw [List.count_eq_zero.mpr hv]
      decide

-- Continuous support includes nonintegral points of the actual paired access.
example : ((230.5 : ℝ), (110 : ℝ)) ∈ support (access [] (0, 0) (1, 0) 0) := by
  rw [access, support_cons_cons]
  apply Or.inl
  norm_num [boundary, cellOrigin, side, SAT.PlanarCompile.side, variablePosition, signal, port,
    PairedPorts.variablePosition, PairedPorts.boundaryPort, PairedPorts.offset,
    Cslib.Orthogonal.segment, realPoint, mem_horizontal, Set.mem_uIcc]

end CslibFrontierTests.PlanarGeometry

namespace CslibFrontierTests.PlanarOccurrence

/-! Literal-position regressions for the paired compiler and its shared canonical paths. -/

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity.SAT.ParsimoniousPlanar
open Cslib.Complexity.SAT.PlanarCompile (occurrencePaths_eq_paths)

private def repeated : CNF ℕ := [[(0, true), (0, false), (0, true)]]

example : (Cslib.Logic.PL.occurrences repeated).map (occurrencePath repeated) = paths repeated :=
  occurrencePaths_eq_paths _

private theorem repeated_width : ∀ c ∈ repeated, c.length ≤ 3 := by
  intro c hc
  simp only [repeated, List.mem_singleton] at hc
  subst c
  decide

private theorem repeated_count : ∀ v, repeated.vars.count v ≤ 3 := by
  intro v
  by_cases hv : v = 0
  · subst v
    decide
  · simp [repeated, CNF.vars, Ne.symm hv]

-- All three source literal positions are preserved in the degree accounting, including repeats.
example : repeated.vars.count 0 = 3 := by decide

example : ∀ v, (formula repeated).vars.count v ≤ 3 :=
  count_vars_formula_le_three repeated_width repeated_count

private def crossed : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(1, true), (0, true), (2, false)]]

private theorem crossed_width : ∀ c ∈ crossed, c.length ≤ 3 := by
  intro c hc
  simp only [crossed, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

private theorem crossed_count : ∀ v, crossed.vars.count v ≤ 3 := by
  intro v
  by_cases hv : v ∈ crossed.vars
  · have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by
      simpa [crossed, CNF.vars, or_assoc, or_left_comm, or_comm] using hv
    rcases hv' with rfl | rfl | rfl <;> decide
  · rw [List.count_eq_zero.mpr hv]
    decide

example : ∀ v, (rawFormula crossed).vars.count v ≤ 3 :=
  count_vars_rawFormula_le_three crossed_width crossed_count

example : ∀ v, (formula crossed).vars.count v ≤ 3 :=
  count_vars_formula_le_three crossed_width crossed_count

-- Empty formulas and unsatisfiable empty clauses introduce no unbounded wire-variable case.
example : ∀ v, (formula []).vars.count v ≤ 3 :=
  count_vars_formula_le_three (by simp) (by simp [CNF.vars])

example : ∀ v, (formula [[]]).vars.count v ≤ 3 :=
  count_vars_formula_le_three (by simp) (by simp [CNF.vars])

end CslibFrontierTests.PlanarOccurrence

namespace CslibFrontierTests.PlanarPaths

/-! Source occurrence indices retain multiplicity and literal order. -/

open Cslib.Logic.PL Cslib.Complexity.SAT.PlanarCompile

private def repeated : CNF ℕ := [[(0, true), (0, false), (0, true)], []]

example : (Cslib.Logic.PL.occurrences repeated).Nodup := Cslib.Logic.PL.occurrences_nodup _

example : (Cslib.Logic.PL.occurrences repeated).length = 3 := by decide

example : (Cslib.Logic.PL.occurrences repeated).map (occurrencePath repeated) = paths repeated :=
  occurrencePaths_eq_paths _

example : (Cslib.Logic.PL.occurrences ([] : CNF ℕ)).Nodup := Cslib.Logic.PL.occurrences_nodup _

example : (Cslib.Logic.PL.occurrences ([[]] : CNF ℕ)).map (occurrencePath [[]]) = paths [[]] :=
  occurrencePaths_eq_paths _

-- This client imports no global Geometry or degree-count module.
private def single : CNF ℕ := [[(0, true)]]

private theorem single_width : ∀ c ∈ single, c.length ≤ 3 := by
  intro c hc
  simp only [single, List.mem_singleton] at hc
  subst c
  decide

private theorem single_count : ∀ v, single.vars.count v ≤ 3 := by
  intro v
  by_cases hv : v = 0
  · subst v
    decide
  · simp [single, CNF.vars, Ne.symm hv]

example : ((paths single).filter fun r => r.contains (3, 4)).length ≤ 1 :=
  paths_filter_length_le_one single_width single_count (by decide +kernel) (by decide)

example : ((paths single).filter fun r => r.contains (3, 4)).length = 1 := by decide +kernel

-- Canonical path certificates are available from the shared path API alone.
private def singleOccurrence : Occurrence ℕ := ⟨0, 0, (0, true)⟩

private theorem single_mem : singleOccurrence ∈ Cslib.Logic.PL.occurrences single := by decide

-- The one incidence edge yields one 33-point path in both APIs.
example : (paths single).map List.length = [33] := by
  rw [paths_eq_unitPaths]
  decide +kernel

example : (occurrencePath single singleOccurrence).length = 33 := by
  rw [occurrencePath_eq_unitPath]
  decide +kernel

example :
    (Cslib.Logic.PL.occurrences single).idxOf singleOccurrence = 0 ∧
    (Cslib.Logic.PL.occurrences single).idxOf singleOccurrence < 1 :=
  ⟨by decide, occurrence_index_lt single_mem⟩

-- The source center is (4, 4), and the only clause center is (12, 12).
example :
    (occurrencePath single singleOccurrence).head? = some (4, 4) ∧
    (occurrencePath single singleOccurrence).getLast? = some (12, 12) := by
  convert occurrencePath_endpoints single_mem using 1 <;> decide +kernel

example :
    (occurrencePath single singleOccurrence).Nodup ∧
    occurrencePath single singleOccurrence ≠ [] ∧
    2 ≤ (occurrencePath single singleOccurrence).length :=
  ⟨occurrencePath_nodup single_mem, occurrencePath_ne_nil single_mem,
    occurrencePath_length_ge_two single_mem⟩

-- The first and last segments are actual unit steps, not supplied path hypotheses.
example : Cslib.Orthogonal.length (4, 4) (3, 4) = 1 :=
  occurrencePath_unit single_mem (e := ((4, 4), (3, 4))) (by decide +kernel)

example :
    let r := occurrencePath single singleOccurrence
    r.getD (r.length - 2) (0, 0) = (11, 12) ∧
    r.getLastD (0, 0) = (12, 12) ∧
    Cslib.Orthogonal.length (r.getD (r.length - 2) (0, 0)) (r.getLastD (0, 0)) = 1 :=
  ⟨by decide +kernel, by decide +kernel, occurrencePath_last_unit single_mem⟩

end CslibFrontierTests.PlanarPaths

namespace CslibFrontierTests.PlanarSemantics

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity.SAT.ParsimoniousPlanar

-- Concrete nonempty actual compiler outputs have satisfying assignments for both polarities.
example : (rawFormula [[(0, true)]]).eval (fun _ => true) = true := by decide +kernel
example : (rawFormula [[(0, false)]]).eval (fun _ => false) = true := by decide +kernel

-- The actual compact output cannot manufacture a model of contradictory unit clauses.
example : ¬ (formula [[(0, true)], [(0, false)]]).Satisfiable := by
  intro hs
  have hsource := (satisfiable_formula_iff [[(0, true)], [(0, false)]]
    (by decide : ∀ c ∈ ([[(0, true)], [(0, false)]] : CNF ℕ), c.length ≤ 3)
    (fun v => (List.count_le_length :
      (CNF.vars ([[(0, true)], [(0, false)]] : CNF ℕ)).count v ≤
        (CNF.vars ([[(0, true)], [(0, false)]] : CNF ℕ)).length).trans (by decide))).1 hs
  obtain ⟨τ, hτ⟩ := hsource
  cases hv : τ 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, hv] at hτ

private def crossedSource : CNF ℕ :=
  [[(0, true), (1, true)], [(1, false), (0, true)]]

-- This instance exercises selected crossings, with different values on the two source wires.
example : crossingSites crossedSource ≠ [] := by decide +kernel

private theorem crossed_width : ∀ c ∈ crossedSource, c.length ≤ 3 := by decide

private theorem crossed_count : ∀ v, crossedSource.vars.count v ≤ 3 := by
  intro v
  by_cases h0 : v = 0
  · subst v
    decide
  by_cases h1 : v = 1
  · subst v
    decide
  simp [crossedSource, CNF.vars, Ne.symm h0, Ne.symm h1]

example : (formula crossedSource).Satisfiable := by
  apply (satisfiable_formula_iff crossedSource crossed_width crossed_count).2
  exact ⟨fun v => v == 0, by decide⟩

example : (formula []).Satisfiable := by
  apply (satisfiable_formula_iff [] (by simp) (by simp [CNF.vars])).2
  exact ⟨fun _ => false, rfl⟩

example : ¬ (formula [[]]).Satisfiable := by
  rw [satisfiable_formula_iff [[]] (by simp) (by simp [CNF.vars])]
  rintro ⟨τ, hτ⟩
  simp [CNF.eval, Clause.eval] at hτ

-- At this actual selected crossing, horizontal true and vertical false coexist in one model.
example : ∃ σ : Variable → Bool, (rawFormula crossedSource).eval σ = true ∧
    σ ((10, 34), Sum.inr (CNF.PairedCrossover.terminal 0 0)) = true ∧
    σ ((10, 34), Sum.inr (CNF.PairedCrossover.terminal 2 0)) = false := by
  let τ : ℕ → Bool := fun v => v == 0
  let σ := extendAssignment crossedSource τ
  obtain ⟨hcompat, hord, hcross⟩ := extendAssignment_compatible crossed_width crossed_count τ
  have hh := hcompat ⟨0, 0, (0, true)⟩ (by decide)
    (fun lane => (signal (crossingSites crossedSource) (10, 34) (9, 34) lane,
      signal (crossingSites crossedSource) (10, 34) (11, 34) lane)) (by
        apply List.mem_iff_getElem.mpr
        refine ⟨40, by decide +kernel, ?_⟩
        funext lane
        fin_cases lane <;> decide +kernel) 0
  have hv := hcompat ⟨0, 1, (1, true)⟩ (by decide)
    (fun lane => (signal (crossingSites crossedSource) (10, 34) (10, 33) lane,
      signal (crossingSites crossedSource) (10, 34) (10, 35) lane)) (by
        apply List.mem_iff_getElem.mpr
        refine ⟨24, by decide +kernel, ?_⟩
        funext lane
        fin_cases lane <;> decide +kernel) 0
  have hp : (10, 34) ∈ crossingSites crossedSource := by decide +kernel
  refine ⟨σ, eval_rawFormula_of_compatible τ σ hcompat hord hcross (by decide), ?_, ?_⟩
  · simpa [signal, port, hp, side, Cslib.Complexity.SAT.PlanarCompile.side, τ] using hh.1
  · simpa [signal, port, hp, side, Cslib.Complexity.SAT.PlanarCompile.side, τ] using hv.1

end CslibFrontierTests.PlanarSemantics
