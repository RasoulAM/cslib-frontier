/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Computability.Complexity.Problems.PlanarPositiveOneInThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.WitnessReadback

namespace CslibFrontierTests.PlanarThreeSATThree

open Cslib.Complexity Cslib.Logic.PL
open PlanarThreeSATThree (ofPlanarWitness toPlanarWitness)

private theorem emptyDrawing : Graph.IsPlanarOrthogonalDrawing
    (SAT.incidenceGraph ([] : CNF ℕ)) ⟨[], []⟩ := by
  refine ⟨rfl, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [SAT.incidenceGraph, Cslib.Logic.PL.occurrences]

example : ([] : CNF ℕ) ∈ PlanarThreeSATThree := by
  refine ⟨⟨?_, ?_, ⟨fun _ => false, rfl⟩⟩, ⟨⟨[], []⟩, emptyDrawing⟩⟩
  · simp
  · simp [CNF.vars]

example : ([[]] : CNF ℕ) ∉ PlanarThreeSATThree := by
  simp [PlanarThreeSATThree, ThreeSATThree, CNF.Satisfiable]

example : ThreeSATThree.syntaxCheck [[(0, true), (0, true), (0, false)]] = true := by decide
example : ThreeSATThree.syntaxCheck [[(0, true)], [(0, true)], [(0, true)], [(0, true)]] =
    false := by decide

-- Width and literal-count violations independently trigger the total rejection branch.
example : toDrawnPlanarThreeSATThree [[(0, true), (1, true), (2, true), (3, true)]] =
    ⟨[[]], ⟨[(0, 0)], []⟩⟩ := by decide +kernel
example : toDrawnPlanarThreeSATThree [[(0, true)], [(0, false)], [(0, true)], [(0, false)]] =
    ⟨[[]], ⟨[(0, 0)], []⟩⟩ := by decide +kernel

-- A succinct binary label takes the actual paired compilation branch.
example : (toPlanarThreeSATThree [[(2 ^ 100, true)]]).length = 319 := by
  change (SAT.ParsimoniousPlanar.formula [[(2 ^ 100, true)]]).length = 319
  rw [SAT.ParsimoniousPlanar.length_formula]
  decide +kernel

-- Original 3SAT inputs use the occurrence splitter before the geometric compiler.
example : (toPlanarThreeSAT [[(7, true)]]).Satisfiable := by
  apply (satisfiable_toPlanarThreeSAT_iff _).2
  exact ⟨by decide, ⟨fun _ => true, rfl⟩⟩

example : (toPlanarThreeSAT [[(7, false)]]).Satisfiable := by
  apply (satisfiable_toPlanarThreeSAT_iff _).2
  exact ⟨by decide, ⟨fun _ => false, rfl⟩⟩

example : ThreeSAT.modelWitness [] (PlanarThreeSATThree.ofPlanarWitness ([], [])) := by
  have hFormula : toPlanarThreeSAT ([] : CNF ℕ) = [] := by decide +kernel
  have hWord : PlanarThreeSATThree.modelWitness (toPlanarThreeSAT []) [] := by
    refine PlanarThreeSATThree.modelWitness_iff.mpr ⟨?_, ?_, _,
      isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT []⟩
    · rw [hFormula]
      exact ⟨rfl, rfl, rfl⟩
    · simp [hFormula, CNF.vars]
  exact PlanarThreeSATThree.modelWitness_ofPlanarWitness
    (PlanarThreeSATThree.modelWitness_iff.mp hWord).1

example : toPlanarWitness ([], []) = [] := by decide +kernel

private def repeatedLabelInput : CNF ℕ := [[(2 ^ 100, true), (7, true), (2 ^ 100, true)]]

-- This fixture has a genuine crossing after occurrence splitting.
set_option linter.hashCommand false in
#guard (SAT.PlanarCompile.crossingSites (toThreeSATThree repeatedLabelInput)).contains (10, 58)

example :
    let target := toPlanarThreeSAT repeatedLabelInput
    let w₀ := toPlanarWitness (repeatedLabelInput, [true, false])
    let w₁ := toPlanarWitness (repeatedLabelInput, [false, true])
    PlanarThreeSATThree.modelWitness target w₀ ∧
    PlanarThreeSATThree.modelWitness target w₁ ∧
    ofPlanarWitness (repeatedLabelInput, w₀) = [true, false] ∧
    ofPlanarWitness (repeatedLabelInput, w₁) = [false, true] ∧
    ¬ PlanarThreeSATThree.modelWitness target (false :: w₀) := by
  intro target w₀ w₁
  have h₀ : ThreeSAT.modelWitness repeatedLabelInput [true, false] := by
    unfold ThreeSAT.modelWitness
    decide +kernel
  have h₁ : ThreeSAT.modelWitness repeatedLabelInput [false, true] := by
    unfold ThreeSAT.modelWitness
    decide +kernel
  have hw₀ : PlanarThreeSATThree.modelWitness target w₀ :=
    PlanarThreeSATThree.modelWitness_toPlanarWitness h₀
  refine ⟨hw₀, PlanarThreeSATThree.modelWitness_toPlanarWitness h₁,
    PlanarThreeSATThree.ofPlanarWitness_toPlanarWitness h₀,
    PlanarThreeSATThree.ofPlanarWitness_toPlanarWitness h₁, fun hb => ?_⟩
  have h := (PlanarThreeSATThree.modelWitness_iff.mp hb).1.2.1.trans
    (PlanarThreeSATThree.modelWitness_iff.mp hw₀).1.2.1.symm
  rw [List.length_cons] at h
  exact Nat.succ_ne_self w₀.length h

example :
    let φ : CNF ℕ := [[(7, true), (7, false), (7, true), (7, false)]]
    φ.Satisfiable ∧ ¬ ∃ w, PlanarThreeSATThree.modelWitness (toPlanarThreeSAT φ) w := by
  intro φ
  refine ⟨⟨fun _ => false, by decide⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h : (φ.all fun c => decide (c.length ≤ 3)) = false := by decide
  exact Bool.noConfusion (h.symm.trans (PlanarThreeSATThree.modelWitness_ofPlanarWitness
    (PlanarThreeSATThree.modelWitness_iff.mp hw).1).1)

example : ¬(toPlanarThreeSAT [[(7, true)], [(7, false)]]).Satisfiable := by
  intro h
  obtain ⟨_, σ, hs⟩ := (satisfiable_toPlanarThreeSAT_iff _).1 h
  cases hv : σ 7 <;> simp [CNF.eval, Clause.eval, Literal.eval, hv] at hs

-- The quantitative statement measures the composed output against original clause/literal size.
example : Graph.drawingFits (toDrawnPlanarThreeSAT [[(2 ^ 100, true)]]).drawing 40320 40320 :=
  toDrawnPlanarThreeSAT_fits _

-- The final language theorem includes the generated continuous drawing certificate.
example : toDrawnPlanarThreeSAT [[(2 ^ 100, true)]] ∈ DrawnPlanarThreeSATThree := by
  apply (mem_DrawnPlanarThreeSATThree_toDrawnPlanarThreeSAT_iff _).2
  exact ⟨by decide, ⟨fun _ => true, rfl⟩⟩

-- Rejection still emits a valid isolated-vertex drawing, but cannot enter the SAT language.
example : Graph.IsPlanarOrthogonalDrawing
    (SAT.incidenceGraph (toPlanarThreeSATThree
      [[(0, true), (1, true), (2, true), (3, true)]]))
    (toDrawnPlanarThreeSATThree [[(0, true), (1, true), (2, true), (3, true)]]).drawing :=
  isPlanarOrthogonalDrawing_toDrawnPlanarThreeSATThree _

example : ⟨[[]], ⟨[(0, 0)], []⟩⟩ ∉ DrawnPlanarThreeSATThree := by
  simp [DrawnPlanarThreeSATThree, ThreeSATThree, CNF.Satisfiable]

-- The generated `enc_structure` rules compose for `DrawnPlanarThreeSATThreeInstance`.
example : Turing.MultiTapeTM.ComputableInPolyTime
    DrawnPlanarThreeSATThreeInstance.formula encDrawnPlanarThreeSATThree encCNF := by
  fun_prop

example : Turing.MultiTapeTM.ComputableInPolyTime
    DrawnPlanarThreeSATThreeInstance.drawing
    encDrawnPlanarThreeSATThree Graph.encOrthogonalDrawing := by
  fun_prop

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun p : CNF ℕ × Graph.OrthogonalDrawing =>
      (⟨p.1, p.2⟩ : DrawnPlanarThreeSATThreeInstance))
    (Cslib.Encoding.encProd encCNF Graph.encOrthogonalDrawing)
    encDrawnPlanarThreeSATThree := by
  fun_prop

example : (default : DrawnPlanarThreeSATThreeInstance) = ⟨default, default⟩ := rfl

-- The paired-port variable and placed-clause encodings are computable via `FinEnum`.
example : SAT.ParsimoniousPlanar.encVariable ((0, 0), .inl (0, 0)) ≠
    SAT.ParsimoniousPlanar.encVariable ((0, 0), .inr .center) := by decide +kernel

-- `encPlacedClause` preserves the former right-nested tuple encoding word-for-word.
example (c : Clause SAT.ParsimoniousPlanar.Variable) (p : Cslib.Orthogonal.Point)
    (rs : List Cslib.Orthogonal.Route) :
    SAT.ParsimoniousPlanar.encPlacedClause ⟨c, p, rs⟩ =
      Cslib.Encoding.encProd
        (Turing.MultiTapeTM.encList (Cslib.Encoding.encProd
          SAT.ParsimoniousPlanar.encVariable Turing.MultiTapeTM.encBool))
        (Cslib.Encoding.encProd Cslib.Orthogonal.encPoint
          (Turing.MultiTapeTM.encList Cslib.Orthogonal.encRoute)) (c, p, rs) := rfl

example : (SAT.ParsimoniousPlanar.encPlacedClause
    ⟨[(((0, 0), .inl (0, 0)), true)], (0, 0), [[(0, 0)]]⟩).isEmpty = false := by decide +kernel

end CslibFrontierTests.PlanarThreeSATThree

/-! Nonempty, signed and rejected source instances of the actual planar positive compiler. -/

namespace CslibFrontierTests.PlanarPositiveOneInThreeSAT

open Cslib.Logic.PL Cslib.Complexity

private def mixedSource : CNF ℕ :=
  [[(0, true), (1, false)], [(0, false), (2, true)]]

/-- Both source polarities are compiled away, while all four models are retained. -/
example : (toPlanarPositiveOneInExactThreeSATThree mixedSource).oneModelCount = 4 := by
  rw [oneModelCount_toPlanarPositiveOneInExactThreeSATThree _ (by decide)]
  decide

/-- The nonempty output has the actual emitted full-segment drawing. -/
example : Graph.IsPlanarOrthogonalDrawing
    (SAT.incidenceGraph (toPlanarPositiveOneInExactThreeSATThree mixedSource))
    (toDrawnPlanarPositiveOneInExactThreeSATThree mixedSource).drawing :=
  isPlanarOrthogonalDrawing_toDrawnPlanarPositiveOneInExactThreeSATThree mixedSource

/-- The emitted drawing passes the planarity guard, so the guarded count keeps all four models. -/
example : SharpDrawnPlanarPositiveOneInExactThreeSATThree
    (toDrawnPlanarPositiveOneInExactThreeSATThree mixedSource) = 4 := by
  rw [SharpDrawnPlanarPositiveOneInExactThreeSATThree]
  split
  · rw [show (toDrawnPlanarPositiveOneInExactThreeSATThree mixedSource).formula =
        toPlanarPositiveOneInExactThreeSATThree mixedSource from rfl,
      sharpPositiveOneInExactThreeSATThree_toPlanarPositiveOneInExactThreeSATThree]
    decide
  · rename_i h
    exact
      (h (isPlanarOrthogonalDrawing_toDrawnPlanarPositiveOneInExactThreeSATThree mixedSource)).elim

example : toPlanarPositiveOneInExactThreeSATThree mixedSource ∈
    PlanarPositiveOneInExactThreeSATThree := by
  apply (mem_PlanarPositiveOneInExactThreeSATThree_toPlanar_iff mixedSource).mpr
  exact ⟨by decide, fun _ => true, by decide⟩

/-- Empty source formulas and empty source clauses retain their different counting meanings. -/
example : (toPlanarPositiveOneInExactThreeSATThree ([] : CNF ℕ)).oneModelCount = 1 := by
  rw [oneModelCount_toPlanarPositiveOneInExactThreeSATThree _ (by simp)]
  decide

example : (toPlanarPositiveOneInExactThreeSATThree ([[]] : CNF ℕ)).oneModelCount = 0 := by
  rw [oneModelCount_toPlanarPositiveOneInExactThreeSATThree _ (by decide)]
  decide

/-- Repeated source variables do not create repeated variables in an output clause. -/
example :
    (toPlanarPositiveOneInExactThreeSATThree [[(0, true), (0, false)]]).oneModelCount = 2 := by
  rw [oneModelCount_toPlanarPositiveOneInExactThreeSATThree _ (by decide)]
  decide

example : ∀ c ∈ toPlanarPositiveOneInExactThreeSATThree [[(0, true), (0, false)]],
    c.length = 3 ∧ (c.map Prod.fst).Nodup :=
  exactClauses_toPlanarPositiveOneInExactThreeSATThree _

/-- The total compiler rejects width-four source syntax even when its ordinary formula is true. -/
example : SharpPositiveOneInExactThreeSATThree
    (toPlanarPositiveOneInExactThreeSATThree
      [[(0, true), (0, false), (0, true), (0, false)]]) = 0 := by
  rw [sharpPositiveOneInExactThreeSATThree_toPlanarPositiveOneInExactThreeSATThree]
  decide

/-- The supplied-drawing count rejects a non-drawing even on a syntactically positive formula. -/
example : SharpDrawnPlanarPositiveOneInExactThreeSATThree ⟨[[(0, true)]], ⟨[], []⟩⟩ = 0 := by
  rw [SharpDrawnPlanarPositiveOneInExactThreeSATThree]
  split
  · rename_i h
    have hc := h.vertexCount
    simp [SAT.incidenceGraph, Cslib.Logic.PL.occurrences] at hc
  · rfl

-- Generated `enc_structure` rules compose for `DrawnPlanarPositiveOneInExactThreeSATThreeInstance`.
example : Turing.MultiTapeTM.ComputableInPolyTime
    DrawnPlanarPositiveOneInExactThreeSATThreeInstance.formula
    encDrawnPlanarPositiveOneInExactThreeSATThree encCNF := by
  fun_prop

example : Turing.MultiTapeTM.ComputableInPolyTime
    DrawnPlanarPositiveOneInExactThreeSATThreeInstance.drawing
    encDrawnPlanarPositiveOneInExactThreeSATThree Graph.encOrthogonalDrawing := by
  fun_prop

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun p : CNF ℕ × Graph.OrthogonalDrawing =>
      (⟨p.1, p.2⟩ : DrawnPlanarPositiveOneInExactThreeSATThreeInstance))
    (Cslib.Encoding.encProd encCNF Graph.encOrthogonalDrawing)
    encDrawnPlanarPositiveOneInExactThreeSATThree := by
  fun_prop

example : (default : DrawnPlanarPositiveOneInExactThreeSATThreeInstance) = ⟨default, default⟩ := rfl

end CslibFrontierTests.PlanarPositiveOneInThreeSAT
