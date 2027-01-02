/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.PlanarPositiveOneInThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.WitnessBijection
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.WitnessReadback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.IdxOf

/-!
# Model-word transport to planar positive exact-one SAT

The existing compiler first planarizes ordinary 3SAT, then replaces each clause by positive
exact-three clauses that require exactly one true literal. The forward map extends a given model
through both stages. The reverse map reads the inherited variables of the second stage, then
uses ordinary planar readback. Both maps use first-occurrence order; compact numbering changes
names but not bit positions.

## Main results

* `PlanarPositiveOneInExactThreeSATThree.modelWitness_toPlanarPositiveWitness` and
  `PlanarPositiveOneInExactThreeSATThree.modelWitness_ofPlanarPositiveWitness`:
  the two maps return canonical model words when the decoded assignment satisfies its formula.
* `PlanarPositiveOneInExactThreeSATThree.ofPlanarPositiveWitness_toPlanarPositiveWitness`:
  transporting and reading back recovers a correctly sized source word exactly, even if it is
  not a model.

## References

The positive clause gadgets are from [HuntMaratheRadhakrishnanStearns1998, Theorem 3.8].
The witness maps and their native polynomial-time certificates are original.
The drawing requirement is semantic; neither map decides planarity of arbitrary inputs.
-/

public section

namespace Cslib.Complexity.PlanarPositiveOneInExactThreeSATThree

open Cslib.Logic.PL Turing.MultiTapeTM
open SAT (readAssignment readAssignment_map computableInPolyTime_readAssignment)

/-- A canonical exact-one model word for a positive occurrence-three formula whose incidence
graph has an orthogonal planar drawing. The drawing is not part of the word. -/
def modelWitness (φ : CNF ℕ) (w : List Bool) : Prop :=
  PositiveOneInExactThreeSATThree.modelWitness φ w ∧
    ∃ d, Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d

/-- A word uses ordinary positive exact-one verification; the drawing is a separate condition. -/
theorem modelWitness_iff {φ : CNF ℕ} {w : List Bool} :
    modelWitness φ w ↔ PositiveOneInExactThreeSATThree.modelWitness φ w ∧
      ∃ d, Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d :=
  Iff.rfl

open CNF.PositiveExactOneCompile
  (encVariable evalOne_rawFormula_extendAssignment
    eval_source_of_rawFormula extendAssignment rawFormula sourceVariable_mem_rawFormula)

private def positiveWord (x : CNF ℕ × List Bool) : List Bool :=
  (rawFormula x.1).distinctVars.map (extendAssignment x.1 (readAssignment x.1.distinctVars x.2))

private def readPositiveWord (x : CNF ℕ × List Bool) : List Bool :=
  x.1.distinctVars.map fun v => readAssignment (rawFormula x.1).distinctVars x.2 (.inl (.inl v))

/-- Extend a 3SAT model word through the existing planar positive exact-one compiler. -/
def toPlanarPositiveWitness (x : CNF ℕ × List Bool) : List Bool :=
  positiveWord (toPlanarThreeSAT x.1, PlanarThreeSATThree.toPlanarWitness x)

/-- Recover a 3SAT model word from the actual compiled positive word and the original formula. -/
def ofPlanarPositiveWitness (x : CNF ℕ × List Bool) : List Bool :=
  PlanarThreeSATThree.ofPlanarWitness (x.1, readPositiveWord (toPlanarThreeSAT x.1, x.2))

private theorem width_planar (φ : CNF ℕ) : ∀ c ∈ toPlanarThreeSAT φ, c.length ≤ 3 :=
  width_toPlanarThreeSATThree (toThreeSATThree φ)

/-- A word that satisfies a width-at-most-three source extends to a canonical positive planar
model word, without a source word-length hypothesis. -/
theorem modelWitness_toPlanarPositiveWitness {φ : CNF ℕ} {w : List Bool}
    (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    (h : φ.eval (readAssignment φ.distinctVars w) = true) :
    modelWitness (toPlanarPositiveOneInExactThreeSATThree φ) (toPlanarPositiveWitness (φ, w)) := by
  let ψ := toPlanarThreeSAT φ
  let u := PlanarThreeSATThree.toPlanarWitness (φ, w)
  let τ := extendAssignment ψ (readAssignment ψ.distinctVars u)
  have hψ := ((PlanarThreeSATThree.modelWitness_iff.mp
    (PlanarThreeSATThree.modelWitness_toPlanarWitness hw h)).1).2.2
  refine ⟨⟨(PositiveOneInExactThreeSATThree.syntaxCheck_iff _).mpr
    ⟨exactClauses_toPlanarPositiveOneInExactThreeSATThree φ,
      positive_toPlanarPositiveOneInExactThreeSATThree φ,
      count_vars_toPlanarPositiveOneInExactThreeSATThree_le φ⟩, ?_, ?_⟩,
    _, isPlanarOrthogonalDrawing_toDrawnPlanarPositiveOneInExactThreeSATThree φ⟩
  · change ((rawFormula ψ).distinctVars.map τ).length = (rawFormula ψ).compact.distinctVars.length
    rw [CNF.distinctVars_compact, List.length_map, List.length_map]
  · exact (CNF.evalOne_compact_readWord (rawFormula ψ) _).trans
      ((CNF.evalOne_congr fun _ hv =>
        readAssignment_map τ (CNF.mem_distinctVars.mpr hv)).trans
          ((evalOne_rawFormula_extendAssignment ψ _ (width_planar φ)).trans hψ))

/-- A word whose assignment passes the compiled exact-one clauses reads back to a canonical
source model word, without a length or drawing premise. -/
theorem modelWitness_ofPlanarPositiveWitness {φ : CNF ℕ} {w : List Bool}
    (h : (toPlanarPositiveOneInExactThreeSATThree φ).evalOne
      (readAssignment (toPlanarPositiveOneInExactThreeSATThree φ).distinctVars w) = true) :
    ThreeSAT.modelWitness φ (ofPlanarPositiveWitness (φ, w)) := by
  let ψ := toPlanarThreeSAT φ
  let τ := readAssignment (rawFormula ψ).distinctVars w
  have hτ : (rawFormula ψ).evalOne τ = true :=
    (CNF.evalOne_compact_readWord (rawFormula ψ) w).symm.trans h
  apply PlanarThreeSATThree.modelWitness_ofPlanarWitness
  exact (CNF.eval_congr fun _ hv => readAssignment_map (fun v => τ (.inl (.inl v)))
    (CNF.mem_distinctVars.mpr hv)).trans (eval_source_of_rawFormula hτ)

private theorem readPositiveWord_positiveWord {ψ : CNF ℕ} {w : List Bool}
    (hw : ∀ c ∈ ψ, c.length ≤ 3) (hlen : w.length = ψ.distinctVars.length) :
    readPositiveWord (ψ, positiveWord (ψ, w)) = w := by
  calc
    _ = ψ.distinctVars.map (readAssignment ψ.distinctVars w) := by
      apply List.map_congr_left
      intro v hv
      exact readAssignment_map (extendAssignment ψ (readAssignment ψ.distinctVars w))
        (CNF.mem_distinctVars.mpr (sourceVariable_mem_rawFormula hw (CNF.mem_distinctVars.mp hv)))
    _ = w := Cslib.ForMathlib.List.map_getD_idxOf ψ.nodup_distinctVars hlen false

/-- Readback recovers every bit of a correctly sized source word, even if it is not a model. -/
theorem ofPlanarPositiveWitness_toPlanarPositiveWitness {φ : CNF ℕ} {w : List Bool}
    (hw : (φ.all fun c => decide (c.length ≤ 3)) = true) (hlen : w.length = φ.distinctVars.length) :
    ofPlanarPositiveWitness (φ, toPlanarPositiveWitness (φ, w)) = w := by
  unfold ofPlanarPositiveWitness toPlanarPositiveWitness
  rw [readPositiveWord_positiveWord (width_planar φ)
    (PlanarThreeSATThree.length_toPlanarWitness φ w)]
  exact PlanarThreeSATThree.ofPlanarWitness_toPlanarWitness hw hlen

private theorem computableInPolyTime_positiveWord :
    ComputableInPolyTime positiveWord (encProd encCNF encBits) encBits := by
  unfold positiveWord
  have hφ := ComputableInPolyTime.fst encCNF encBits
  refine ComputableInPolyTime.mapToBitsWithInput
    ((CNF.computableInPolyTime_distinctVars (encVariable encNat)).comp
      ((CNF.PositiveExactOneCompile.computableInPolyTime_rawFormula encNat).comp hφ)) ?_
  refine CNF.PositiveExactOneCompile.computableInPolyTime_extendAssignment
    (σ := fun x => readAssignment x.1.distinctVars x.2) hφ ?_
  exact computableInPolyTime_readAssignment
    ((CNF.computableInPolyTime_distinctVars encNat).comp (hφ.comp (.fst _ _)))
    ((ComputableInPolyTime.snd encCNF encBits).comp (.fst _ _)) (.snd _ _)

private theorem computableInPolyTime_readPositiveWord :
    ComputableInPolyTime readPositiveWord (encProd encCNF encBits) encBits := by
  unfold readPositiveWord
  have hφ := ComputableInPolyTime.fst encCNF encBits
  refine ComputableInPolyTime.mapToBitsWithInput
    ((CNF.computableInPolyTime_distinctVars encNat).comp hφ) ?_
  refine computableInPolyTime_readAssignment
    ((CNF.computableInPolyTime_distinctVars (encVariable encNat)).comp
      ((CNF.PositiveExactOneCompile.computableInPolyTime_rawFormula encNat).comp
        (hφ.comp (.fst _ _))))
    ((ComputableInPolyTime.snd encCNF encBits).comp (.fst _ _)) ?_
  unfold encVariable CNF.PositiveExactOne.encVariable CNF.FromSAT.encVariable
  exact (ComputableInPolyTime.sumInl _ _).comp
    ((ComputableInPolyTime.sumInl _ _).comp (.snd _ _))

/-- Forward transport is native polynomial-time on the framed formula and bit-word input,
including on inputs that are not valid canonical words. -/
theorem computableInPolyTime_toPlanarPositiveWitness :
    ComputableInPolyTime toPlanarPositiveWitness (encProd encCNF encBits) encBits :=
  computableInPolyTime_positiveWord.comp
    ((computableInPolyTime_toPlanarThreeSAT.comp (.fst _ _)).prod
      PlanarThreeSATThree.computableInPolyTime_toPlanarWitness)

/-- Readback is native polynomial-time on the same framed input, without a validity assumption. -/
theorem computableInPolyTime_ofPlanarPositiveWitness :
    ComputableInPolyTime ofPlanarPositiveWitness (encProd encCNF encBits) encBits :=
  PlanarThreeSATThree.computableInPolyTime_ofPlanarWitness.comp
    ((ComputableInPolyTime.fst encCNF encBits).prod
      (computableInPolyTime_readPositiveWord.comp
        ((computableInPolyTime_toPlanarThreeSAT.comp (.fst _ _)).prod (.snd _ _))))

end Cslib.Complexity.PlanarPositiveOneInExactThreeSATThree
