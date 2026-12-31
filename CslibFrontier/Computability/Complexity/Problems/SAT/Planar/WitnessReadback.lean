/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.PlanarThreeSATThree
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT.ModelWitness
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedCounting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.CopyReadback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel

/-!
# Model-word transport through parsimonious planar 3SAT compilation

Given a canonical model word for the original formula, copy its bits to each numbered
occurrence, carry those bits along the compiler's paths, and fill each paired crossover
from its two incoming bits. The compiled assignment is written in compact variable order.

Given the original formula and a canonical model word for its compiled formula, read a bit at
the fixed port of each first occurrence's copy. Compaction preserves the order of the occurring
variables, so the input word's slots can be looked up against structured labels. This recovers
values only for the occurring variables, not an arbitrary assignment outside them.

Use `PlanarThreeSATThree.modelWitness_iff` to build or unpack a target witness.

## Main results

* `PlanarThreeSATThree.modelWitness_ofPlanarWitness`: every valid compiled word reads back to a
  source model word.
* `PlanarThreeSATThree.computableInPolyTime_ofPlanarWitness`: readback is polynomial-time on the
  native multitape TM.
* `searchReducible_ThreeSAT_PlanarThreeSATThree`: the actual planar compiler and readback give
  a search reduction to canonical words for planar 3SAT with at most three occurrences.
* `PlanarThreeSATThree.modelWitness_toPlanarWitness`: forward transport gives a valid
  canonical word for the actual compiled formula.
* `PlanarThreeSATThree.computableInPolyTime_toPlanarWitness`: forward transport is native
  polynomial-time, including on malformed words.
* `PlanarThreeSATThree.ofPlanarWitness_toPlanarWitness`: readback of a transported source
  word recovers that word exactly.

The target's drawing requirement is semantic. The compiler constructs its own valid drawing;
the result does not give a procedure for deciding arbitrary drawing validity.

## References

[Hunt, Marathe, Radhakrishnan and Stearns][HuntMaratheRadhakrishnanStearns1998],
Theorem 3.2 and Claim 3.3, are background for the underlying parsimonious crossover. This is
an original transport result for the library's paired-port orthogonal compiler and word encoding.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM
open SAT (readAssignment readAssignment_map)
open SAT.ParsimoniousPlanar (Variable encVariable extendAssignment rawFormula sourceValue)
open ThreeSATThree (extendCopies numberCopy restrictCopies)

/-- Canonical model words of occurrence-three CNFs with an orthogonal incidence drawing. -/
def PlanarThreeSATThree.modelWitness (φ : CNF ℕ) (w : List Bool) : Prop :=
  ThreeSAT.modelWitness φ w ∧ (∀ v, φ.vars.count v ≤ 3) ∧
    ∃ d, Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d

/-- The target word certifies the ordinary assignment; the occurrence bound and drawing are
properties of the formula, not extra data in the word. -/
theorem PlanarThreeSATThree.modelWitness_iff {φ : CNF ℕ} {w : List Bool} :
    modelWitness φ w ↔
      ThreeSAT.modelWitness φ w ∧ (∀ v, φ.vars.count v ≤ 3) ∧
        ∃ d, Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph φ) d :=
  Iff.rfl

/-- The semantic drawing requirement selects exactly the existing planar decision language. -/
theorem PlanarThreeSATThree.searchDomain_modelWitness :
    searchDomain modelWitness = PlanarThreeSATThree := by
  ext φ
  have h : (∃ w, ThreeSAT.modelWitness φ w) ↔ φ ∈ ThreeSAT := by
    rw [← ThreeSAT.searchDomain_modelWitness, mem_searchDomain]
  rw [mem_searchDomain]
  constructor
  · rintro ⟨w, hw, hc, hd⟩
    obtain ⟨hwid, hs⟩ := h.mp ⟨w, hw⟩
    exact ⟨⟨hwid, hc, hs⟩, hd⟩
  · rintro ⟨⟨hwid, hc, hs⟩, hd⟩
    obtain ⟨w, hw⟩ := h.mpr ⟨hwid, hs⟩
    exact ⟨w, hw, hc, hd⟩

/-- Read one bit per occurring variable of the original CNF from a compiled canonical word. -/
def PlanarThreeSATThree.ofPlanarWitness (x : CNF ℕ × List Bool) : List Bool :=
  let ψ := toThreeSATThree x.1
  let τ := readAssignment (rawFormula ψ).distinctVars x.2
  x.1.distinctVars.map (restrictCopies x.1 fun o => sourceValue ψ τ (numberCopy o))

open PlanarThreeSATThree (ofPlanarWitness)

private theorem toPlanarThreeSAT_eq_compact (φ : CNF ℕ) :
    toPlanarThreeSAT φ = (rawFormula (toThreeSATThree φ)).compact := by
  have hg := (ThreeSATThree.syntaxCheck_iff _).2
    ⟨width_toThreeSATThree φ, count_vars_toThreeSATThree_le φ⟩
  simp only [toPlanarThreeSAT, toDrawnPlanarThreeSAT, toDrawnPlanarThreeSATThree, hg,
    ↓reduceIte, SAT.ParsimoniousPlanar.formula]

private theorem eval_readAssignment_compact {V : Type} [DecidableEq V]
    (raw : CNF V) (w : List Bool) :
    raw.compact.eval (readAssignment raw.compact.distinctVars w) =
      raw.eval (readAssignment raw.distinctVars w) := by
  calc
    _ = raw.eval (readAssignment raw.compact.distinctVars w ∘ raw.vars.idxOf) := by
      simp only [CNF.compact, CNF.eval_relabel, Function.comp_def]
    _ = _ := CNF.eval_congr fun _ h => CNF.getD_idxOf_distinctVars_compact raw w false h

/-- Every canonical model word of the compiled formula reads back to a canonical source word,
with no input width hypothesis required. -/
theorem PlanarThreeSATThree.modelWitness_ofPlanarWitness {φ : CNF ℕ} {w : List Bool}
    (h : ThreeSAT.modelWitness (toPlanarThreeSAT φ) w) :
    ThreeSAT.modelWitness φ (ofPlanarWitness (φ, w)) := by
  let ψ := toThreeSATThree φ
  let raw := rawFormula ψ
  let τ := readAssignment raw.distinctVars w
  have hout : (toPlanarThreeSAT φ).eval
      (readAssignment (toPlanarThreeSAT φ).distinctVars w) = true := h.2.2
  have hsrc := (satisfiable_toPlanarThreeSAT_iff φ).mp ⟨_, hout⟩
  have hw : (φ.all fun c => decide (c.length ≤ 3)) = true := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hsrc.1
  rw [toPlanarThreeSAT_eq_compact] at hout
  have hraw : raw.eval τ = true := (eval_readAssignment_compact raw w).symm.trans hout
  have hsplit : (toThreeSATThree φ).eval (sourceValue ψ τ) = true :=
    SAT.ParsimoniousPlanar.eval_source_of_rawFormula
      (width_toThreeSATThree φ) (count_vars_toThreeSATThree_le φ) hraw
  rw [ThreeSATThree.toThreeSATThree_eq_relabel hw, CNF.eval_relabel] at hsplit
  refine ⟨hw, by simp only [ofPlanarWitness, List.length_map], ?_⟩
  exact (CNF.eval_congr fun _ hv =>
      readAssignment_map _ (CNF.mem_distinctVars.mpr hv)).trans
    (ThreeSATThree.eval_restrictCopies hsplit)

private theorem computableInPolyTime_sourceValueWord {A : Type}
    {input : A ↪ List Bool} {ψ : A → CNF ℕ} {w : A → List Bool} {v : A → ℕ}
    (hψ : ComputableInPolyTime ψ input encCNF)
    (hw : ComputableInPolyTime w input encBits) (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun a =>
      sourceValue (ψ a) (readAssignment (rawFormula (ψ a)).distinctVars (w a)) (v a))
      input encBool := by
  unfold sourceValue
  refine SAT.computableInPolyTime_readAssignment (enc := encVariable) ?_ hw ?_
  · exact (CNF.computableInPolyTime_distinctVars encVariable).comp
      (SAT.ParsimoniousPlanar.computableInPolyTime_rawFormula.comp hψ)
  · have hi := ComputableInPolyTime.idxOfWithInput
      (SAT.computableInPolyTime_distinctVars.comp hψ) hv
    rw [encVariable]
    exact (SAT.PlanarCompile.computable_layoutCenter.comp hi).prod (.const (Sum.inl (0, 0)))

/-- Canonical word readback runs in native polynomial time, including on malformed words. -/
theorem PlanarThreeSATThree.computableInPolyTime_ofPlanarWitness :
    ComputableInPolyTime ofPlanarWitness (encProd encCNF encBits) encBits := by
  unfold ofPlanarWitness
  refine ComputableInPolyTime.mapToBitsWithInput
    (SAT.computableInPolyTime_distinctVars.comp (.fst _ _)) ?_
  refine ThreeSATThree.computableInPolyTime_restrictCopies (by fun_prop) (by fun_prop) ?_
  exact computableInPolyTime_sourceValueWord
    (computableInPolyTime_toThreeSATThree.comp (by fun_prop)) (by fun_prop)
    (ThreeSATThree.computableInPolyTime_numberCopy.comp (.snd _ _))

/-- The existing instance compiler and word readback reduce canonical 3SAT search to canonical
planar 3SAT search with at most three occurrences per variable. -/
theorem searchReducible_ThreeSAT_PlanarThreeSATThree :
    SearchReducible encCNF encCNF ThreeSAT.modelWitness PlanarThreeSATThree.modelWitness := by
  refine ⟨toPlanarThreeSAT, ofPlanarWitness, computableInPolyTime_toPlanarThreeSAT,
    PlanarThreeSATThree.computableInPolyTime_ofPlanarWitness, ?_, fun _ _ h =>
      PlanarThreeSATThree.modelWitness_ofPlanarWitness
        (PlanarThreeSATThree.modelWitness_iff.mp h).1⟩
  intro φ h
  rw [ThreeSAT.searchDomain_modelWitness] at h
  rw [PlanarThreeSATThree.searchDomain_modelWitness]
  exact (mem_PlanarThreeSATThree_toPlanarThreeSAT_iff φ).mpr h

private theorem modelWitness_map_raw {φ : CNF ℕ} {τ : Variable → Bool}
    (hτ : (rawFormula (toThreeSATThree φ)).eval τ = true) :
    PlanarThreeSATThree.modelWitness (toPlanarThreeSAT φ)
      ((rawFormula (toThreeSATThree φ)).distinctVars.map τ) := by
  let ψ := toThreeSATThree φ
  let raw := rawFormula ψ
  let w := raw.distinctVars.map τ
  refine ⟨⟨?_, ?_, ?_⟩, count_vars_toPlanarThreeSATThree ψ, _,
    isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT φ⟩
  · have hw : ∀ c ∈ toPlanarThreeSAT φ, c.length ≤ 3 := width_toPlanarThreeSATThree ψ
    simpa only [List.all_eq_true, decide_eq_true_eq] using hw
  · rw [toPlanarThreeSAT_eq_compact, CNF.distinctVars_compact, List.length_map, List.length_map]
  · change (toPlanarThreeSAT φ).eval (readAssignment (toPlanarThreeSAT φ).distinctVars w) = true
    rw [toPlanarThreeSAT_eq_compact, eval_readAssignment_compact]
    exact (CNF.eval_congr fun _ h => readAssignment_map τ (CNF.mem_distinctVars.mpr h)).trans hτ

/-- Write the canonical model word obtained by extending the source word through the
occurrence splitter and the paired planar compiler. -/
def PlanarThreeSATThree.toPlanarWitness (x : CNF ℕ × List Bool) : List Bool :=
  let ψ := toThreeSATThree x.1
  let τ := readAssignment x.1.distinctVars x.2
  (rawFormula ψ).distinctVars.map (extendAssignment ψ (extendCopies x.1 τ))

/-- Every valid source word extends to a valid word for the actual compiled formula. -/
theorem PlanarThreeSATThree.modelWitness_toPlanarWitness {φ : CNF ℕ} {w : List Bool}
    (h : ThreeSAT.modelWitness φ w) :
    modelWitness (toPlanarThreeSAT φ) (toPlanarWitness (φ, w)) :=
  modelWitness_map_raw ((SAT.ParsimoniousPlanar.extendAssignment_spec
    (width_toThreeSATThree φ) (count_vars_toThreeSATThree_le φ) _
    (ThreeSATThree.eval_extendCopies h.1 h.2.2)).1)

/-- Reading a transported canonical source word back from the compiled formula recovers
the entire source word, including its order and length. -/
theorem PlanarThreeSATThree.ofPlanarWitness_toPlanarWitness {φ : CNF ℕ} {w : List Bool}
    (h : ThreeSAT.modelWitness φ w) : ofPlanarWitness (φ, toPlanarWitness (φ, w)) = w := by
  let ψ := toThreeSATThree φ
  let ρ := readAssignment φ.distinctVars w
  let σ := extendCopies φ ρ
  let τ := extendAssignment ψ σ
  have hσ : ψ.eval σ = true := ThreeSATThree.eval_extendCopies h.1 h.2.2
  have hread := (SAT.ParsimoniousPlanar.extendAssignment_spec
    (width_toThreeSATThree φ) (count_vars_toThreeSATThree_le φ) σ hσ).2
  refine (Eq.trans ?_ (Cslib.ForMathlib.List.map_getD_idxOf φ.nodup_distinctVars h.2.1 false))
  change ofPlanarWitness (φ, (rawFormula ψ).distinctVars.map τ) = φ.distinctVars.map ρ
  unfold ofPlanarWitness
  apply List.map_congr_left
  intro v hv
  obtain ⟨o, ho, hfirst, hvar⟩ :=
    ThreeSATThree.exists_find?_copy_eq_some (CNF.mem_distinctVars.mp hv)
  have hn : numberCopy o ∈ ψ.vars := by
    simp only [ψ, ThreeSATThree.toThreeSATThree_eq_relabel h.1, CNF.vars_relabel]
    exact List.mem_map.mpr ⟨o, ThreeSATThree.mem_copy_iff.mpr ho, rfl⟩
  simp only [restrictCopies, hfirst, Option.elim]
  exact (readAssignment_map τ (CNF.mem_distinctVars.mpr
    (SAT.ParsimoniousPlanar.sourceVariable_mem_rawFormula hn))).trans
    ((hread _ hn).trans ((ThreeSATThree.extendCopies_numberCopy ρ ho).trans (congrArg ρ hvar)))

private theorem computableInPolyTime_extension {A : Type} {input : A ↪ List Bool}
    {φ : A → CNF ℕ} {v : A → Variable} {τ : A → ℕ → Bool}
    (hφ : ComputableInPolyTime φ input encCNF) (hv : ComputableInPolyTime v input encVariable)
    (hτ : ComputableInPolyTime (fun p : A × ℕ => τ p.1 p.2)
      (encProd input encNat) encBool) :
    ComputableInPolyTime (fun x => extendAssignment (φ x) (τ x) (v x)) input encBool := by
  let tagEncoding := encFinEnum ((Fin 4 × Fin 2) ⊕ CNF.PairedCrossover.Variable)
  have hv' : ComputableInPolyTime v input (encProd Orthogonal.encPoint tagEncoding) := hv
  have hp := (ComputableInPolyTime.fst _ _).comp hv'
  have htag := (ComputableInPolyTime.snd _ _).comp hv'
  have hbit (d : Option Orthogonal.Point) :
      ComputableInPolyTime (fun x => (SAT.PlanarCompile.pathSource? (φ x) (v x).1 d).elim
        false (τ x)) input encBool :=
    .optionElimWithInput (SAT.PlanarCompile.computableInPolyTime_pathSource? hφ hp (.const d))
      (.const false) hτ
  have htable : ComputableInPolyTime (fun x :
      (Bool × (Bool × Bool)) × ((Fin 4 × Fin 2) ⊕ CNF.PairedCrossover.Variable) =>
        x.2.elim (fun _ => x.1.1) (CNF.PairedCrossover.canonicalExtension x.1.2.1 x.1.2.2))
      (encProd (encProd encBool (encProd encBool encBool)) tagEncoding) encBool := .of_finite _
  exact htable.comp (((hbit none).prod ((hbit (some (1, 0))).prod
    (hbit (some (0, 1))))).prod htag)

/-- Canonical forward transport is polynomial-time on the native multitape TM under binary
CNF encodings, without assuming that the second input is a valid word. -/
theorem PlanarThreeSATThree.computableInPolyTime_toPlanarWitness :
    ComputableInPolyTime toPlanarWitness (encProd encCNF encBits) encBits := by
  unfold toPlanarWitness
  have hψ := computableInPolyTime_toThreeSATThree.comp (ComputableInPolyTime.fst encCNF encBits)
  refine ComputableInPolyTime.mapToBitsWithInput
    ((CNF.computableInPolyTime_distinctVars encVariable).comp
      (SAT.ParsimoniousPlanar.computableInPolyTime_rawFormula.comp hψ)) ?_
  refine computableInPolyTime_extension (hψ.comp (.fst _ _)) (.snd _ _) ?_
  refine ThreeSATThree.computableInPolyTime_extendCopies (by fun_prop) (.snd _ _) ?_
  exact SAT.computableInPolyTime_readAssignment
    (SAT.computableInPolyTime_distinctVars.comp (by fun_prop)) (by fun_prop) (.snd _ _)

private def repeatedLabelInput : CNF ℕ := [[(2 ^ 100, true), (7, true), (2 ^ 100, true)]]

private theorem repeatedLabel_readback {a b : Bool} (hab : (a || b) = true) :
    ∃ w, PlanarThreeSATThree.modelWitness (toPlanarThreeSAT repeatedLabelInput) w ∧
      ofPlanarWitness (repeatedLabelInput, w) = [a, b] := by
  have h : ThreeSAT.modelWitness repeatedLabelInput [a, b] := by
    unfold ThreeSAT.modelWitness
    cases a <;> cases b <;> (first | contradiction | decide +kernel)
  exact ⟨_, PlanarThreeSATThree.modelWitness_toPlanarWitness h,
    PlanarThreeSATThree.ofPlanarWitness_toPlanarWitness h⟩

private example : PlanarThreeSATThree.toPlanarWitness ([], []) = [] := by decide +kernel

private example :
    (∃ w, PlanarThreeSATThree.modelWitness (toPlanarThreeSAT repeatedLabelInput) w ∧
      ofPlanarWitness (repeatedLabelInput, w) = [true, false] ∧
      ¬ PlanarThreeSATThree.modelWitness (toPlanarThreeSAT repeatedLabelInput) (false :: w)) ∧
      (∃ w, PlanarThreeSATThree.modelWitness (toPlanarThreeSAT repeatedLabelInput) w ∧
        ofPlanarWitness (repeatedLabelInput, w) = [false, true]) := by
  refine ⟨?_, repeatedLabel_readback rfl⟩
  obtain ⟨w, hw, hr⟩ := repeatedLabel_readback (a := true) (b := false) rfl
  refine ⟨w, hw, hr, fun hb => ?_⟩
  have h := hb.1.2.1.trans hw.1.2.1.symm
  exact Nat.succ_ne_self _ h

private example :
    let φ : CNF ℕ := [[(7, true), (7, false), (7, true), (7, false)]]
    φ.Satisfiable ∧ ¬ ∃ w, PlanarThreeSATThree.modelWitness (toPlanarThreeSAT φ) w := by
  intro φ
  refine ⟨⟨fun _ => false, by decide⟩, ?_⟩
  rintro ⟨w, hw⟩
  have h : (φ.all fun c => decide (c.length ≤ 3)) = false := by decide
  exact Bool.noConfusion (h.symm.trans (PlanarThreeSATThree.modelWitness_ofPlanarWitness hw.1).1)

end Cslib.Complexity
