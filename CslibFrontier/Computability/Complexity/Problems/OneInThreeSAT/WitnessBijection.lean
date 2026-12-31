/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT.DistinctVerifier
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Logics.Propositional.CNF.ExactOne.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime

/-!
# Polynomial-time witness bijection for positive exact-one SAT

A witness has exactly one bit for each occurring variable, ordered by first occurrence.
Both maps take the original formula as well as a witness word.

In the forward direction, copy each source bit, extend through the two exact-one gadgets,
then list the raw target bits; compaction preserves their order. In the backward direction,
read the bit at the doubly inherited label of the first copy of each original variable.
The implication cycles make all copies agree, and the two unique-extension lemmas determine
every occurring auxiliary bit. An input of unsupported width has no source or target
witnesses, independently of its ordinary satisfiability.

The lookup scans use polynomial-size occurrence and distinct-variable lists. Original
labels and numbered copies stay binary; only clause and literal positions and list lookup
ranks need unary encodings.

## Main results

* `polyTimeWitnessBijection_toPositiveOneInExactThreeSATThree`: the polynomial-time instance
  compiler and two polynomial-time inverse maps on its canonical witnesses.
* `ThreeSAT.modelWitness_mem_FNP` and
  `PositiveOneInExactThreeSATThree.modelWitness_mem_FNP`: the two relations belong to `FNP`.
* The two `searchDomain_modelWitness` theorems identify their instance domains with the
  existing decision languages.

## References

* [Yato, *Complexity and Completeness of Finding Another Solution and Its Application to
  Puzzles*][Yato2003MasterThesis], Definitions 2.4–2.5 (p. 9), for the another-solution problem
  and reductions with a polynomial-time forward bijection. The inverse-time certificate here
  is additional. This is a direct proof for the nonplanar positive compiler, not the
  signed 1-in-3 SAT completeness result of Theorem 2.9 (pp. 12–13).
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

private def readAssignment {V : Type} [DecidableEq V]
    (vars : List V) (w : List Bool) (v : V) : Bool :=
  w.getD (vars.idxOf v) false

private theorem readAssignment_map {V : Type} [DecidableEq V]
    {vars : List V} (σ : V → Bool) {v : V} (hv : v ∈ vars) :
    readAssignment vars (vars.map σ) v = σ v :=
  Cslib.ForMathlib.List.getD_map_idxOf σ hv false

private theorem map_readAssignment {V : Type} [DecidableEq V] {vars : List V} (hv : vars.Nodup)
    {w : List Bool} (hw : w.length = vars.length) : vars.map (readAssignment vars w) = w :=
  Cslib.ForMathlib.List.map_getD_idxOf hv hw false

/-- A satisfying assignment for a width-at-most-three CNF, in first-occurrence variable order
with exactly one bit per occurring variable. -/
@[expose] def ThreeSAT.modelWitness (φ : CNF ℕ) (w : List Bool) : Prop :=
  (φ.all fun c => decide (c.length ≤ 3)) = true ∧
    w.length = φ.distinctVars.length ∧ SAT.distinctVerifier (φ, w) = true

/-- An exact-one satisfying assignment for a positive exact-three CNF with occurrence bound
three, in first-occurrence variable order with exactly one bit per occurring variable. -/
@[expose] def PositiveOneInExactThreeSATThree.modelWitness (φ : CNF ℕ) (w : List Bool) : Prop :=
  PositiveOneInExactThreeSATThree.syntaxCheck φ = true ∧
    w.length = φ.distinctVars.length ∧
      φ.evalOne (fun v => w.getD (φ.distinctVars.idxOf v) false) = true

/-- Canonical ordinary witnesses give exactly the existing 3SAT language. -/
theorem ThreeSAT.searchDomain_modelWitness : searchDomain modelWitness = ThreeSAT := by
  ext φ
  rw [mem_searchDomain]
  constructor
  · rintro ⟨w, hw, _, he⟩
    exact ⟨by simpa only [List.all_eq_true, decide_eq_true_eq] using hw,
      readAssignment φ.distinctVars w, he⟩
  · rintro ⟨hw, σ, hσ⟩
    refine ⟨φ.distinctVars.map σ, ?_, by simp, ?_⟩
    · simpa only [List.all_eq_true, decide_eq_true_eq] using hw
    · exact (CNF.eval_congr fun _ hv => readAssignment_map σ (CNF.mem_distinctVars.mpr hv)).trans hσ

/-- Canonical exact-one witnesses give exactly the existing restricted positive language. -/
theorem PositiveOneInExactThreeSATThree.searchDomain_modelWitness :
    searchDomain modelWitness = PositiveOneInExactThreeSATThree := by
  ext φ
  rw [mem_searchDomain, mem_iff_syntaxCheck]
  constructor
  · rintro ⟨w, hs, _, he⟩
    exact ⟨hs, readAssignment φ.distinctVars w, he⟩
  · rintro ⟨hs, σ, hσ⟩
    refine ⟨φ.distinctVars.map σ, hs, by simp, ?_⟩
    exact (CNF.evalOne_congr fun _ hv => readAssignment_map σ
      (CNF.mem_distinctVars.mpr hv)).trans hσ

/-- The framed encoding of an ordinary binary CNF and a witness bit word, in that order. -/
private abbrev encCNFWithBits := encProd encCNF encBits

private def readCopy (φ : CNF ℕ) (σ : ℕ → Bool) (n : ℕ) : Bool :=
  let o := φ.occurrenceClauses.vars.find? (fun o => ThreeSATThree.numberCopy o == n)
  (o.map fun o => σ o.1).getD false

private abbrev compiledRaw (φ : CNF ℕ) :=
  CNF.PositiveExactOneCompile.rawFormula (toThreeSATThree φ)

private def extendRaw (φ : CNF ℕ) (σ : ℕ → Bool) : CNF.PositiveExactOneCompile.Variable ℕ → Bool :=
  let split := toThreeSATThree φ
  CNF.PositiveExactOne.extend (CNF.FromSAT.formula split)
    (CNF.FromSAT.assignment split (readCopy φ σ))

private def restrictCopies (φ : CNF ℕ) (τ : (ℕ × ℕ × ℕ) → Bool) (v : ℕ) : Bool :=
  (φ.occurrenceClauses.vars.find? fun o => o.1 == v).elim false τ

private def restrictRaw (φ : CNF ℕ) (τ : CNF.PositiveExactOneCompile.Variable ℕ → Bool) :
    ℕ → Bool :=
  restrictCopies φ fun o => τ (.inl (.inl (ThreeSATThree.numberCopy o)))

namespace PositiveOneInExactThreeSATThree

/-- Given the original formula and a 3SAT model word, extend the word through the existing
positive exact-one compiler. -/
def toPositiveWitness (x : CNF ℕ × List Bool) : List Bool :=
  (compiledRaw x.1).distinctVars.map (extendRaw x.1 (readAssignment x.1.distinctVars x.2))

/-- Recover a 3SAT model word from the compiled formula's word and the original formula. -/
def ofPositiveWitness (x : CNF ℕ × List Bool) : List Bool :=
  x.1.distinctVars.map (restrictRaw x.1 (readAssignment (compiledRaw x.1).distinctVars x.2))

end PositiveOneInExactThreeSATThree

open PositiveOneInExactThreeSATThree (toPositiveWitness ofPositiveWitness)

private theorem syntaxCheck_compiled (φ : CNF ℕ) :
    PositiveOneInExactThreeSATThree.syntaxCheck (toPositiveOneInExactThreeSATThree φ) = true :=
  (PositiveOneInExactThreeSATThree.syntaxCheck_iff _).mpr
    ⟨exactClauses_toPositiveOneInExactThreeSATThree φ,
      positive_toPositiveOneInExactThreeSATThree φ,
      count_vars_toPositiveOneInExactThreeSATThree_le φ⟩

private theorem split_eq {φ : CNF ℕ} (hw : (φ.all fun c => decide (c.length ≤ 3)) = true) :
    toThreeSATThree φ = φ.toThreeOccurrence.relabel ThreeSATThree.numberCopy := by
  simp only [toThreeSATThree, ite_eq_left hw]

private theorem mem_copy_iff {φ : CNF ℕ} {o : ℕ × ℕ × ℕ} :
    o ∈ φ.toThreeOccurrence.vars ↔ o ∈ φ.occurrenceClauses.vars := by
  simp only [← List.count_pos_iff, CNF.count_vars_toThreeOccurrence]
  omega

private theorem firstCopy {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) :
    ∃ o ∈ φ.occurrenceClauses.vars,
      (φ.occurrenceClauses.vars.find? fun p => p.1 == v) = some o ∧ o.1 = v := by
  apply List.find?_of_mem_map
  rwa [CNF.map_fst_vars_occurrenceClauses]

private theorem readCopy_numberCopy {φ : CNF ℕ} (σ : ℕ → Bool) {o : ℕ × ℕ × ℕ}
    (ho : o ∈ φ.occurrenceClauses.vars) :
    readCopy φ σ (ThreeSATThree.numberCopy o) = σ o.1 := by
  obtain ⟨p, _, hp, hpo⟩ := List.find?_of_mem_map
    (List.mem_map.2 ⟨o, ho, rfl⟩ : ThreeSATThree.numberCopy o ∈
      φ.occurrenceClauses.vars.map ThreeSATThree.numberCopy)
  have : p = o := ThreeSATThree.numberCopy_injective hpo
  subst p
  simp only [readCopy, hp, Option.map_some, Option.getD_some]

private theorem restrictCopies_eq {φ : CNF ℕ} {τ : (ℕ × ℕ × ℕ) → Bool}
    (hτ : φ.toThreeOccurrence.eval τ = true) {o : ℕ × ℕ × ℕ}
    (ho : o ∈ φ.occurrenceClauses.vars) : restrictCopies φ τ o.1 = τ o := by
  have hv : o.1 ∈ φ.vars := by
    rw [← CNF.map_fst_vars_occurrenceClauses]
    exact List.mem_map.2 ⟨o, ho, rfl⟩
  obtain ⟨p, hp, hfind, he⟩ := firstCopy hv
  simpa only [restrictCopies, hfind, Option.elim] using
    CNF.copies_agree hτ hp ho he

private theorem evalOne_extendRaw {φ : CNF ℕ} (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    {σ : ℕ → Bool} (hσ : φ.eval σ = true) :
    (compiledRaw φ).evalOne (extendRaw φ σ) = true := by
  have hs : (toThreeSATThree φ).eval (readCopy φ σ) = true := by
    rw [split_eq hw, CNF.eval_relabel]
    exact (CNF.eval_toThreeOccurrence_iff _ _).mpr
      ⟨σ, hσ, fun _ ho => (readCopy_numberCopy σ ho).symm⟩
  exact (CNF.PositiveExactOne.evalOne_formula_extend _ _).trans
    ((CNF.FromSAT.evalOne_formula_assignment _ _ (width_toThreeSATThree _)).trans hs)

private theorem eval_split_of_evalOne_raw {φ : CNF ℕ}
    (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    {τ : CNF.PositiveExactOneCompile.Variable ℕ → Bool}
    (hτ : (compiledRaw φ).evalOne τ = true) :
    φ.toThreeOccurrence.eval (fun o => τ (.inl (.inl (ThreeSATThree.numberCopy o)))) = true := by
  have h := CNF.FromSAT.formula_sound _ (width_toThreeSATThree φ) _
    (CNF.PositiveExactOne.evalOne_of_formula _ τ hτ)
  rwa [split_eq hw, CNF.eval_relabel] at h

private theorem eval_restrictRaw {φ : CNF ℕ} (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    {τ : CNF.PositiveExactOneCompile.Variable ℕ → Bool}
    (hτ : (compiledRaw φ).evalOne τ = true) : φ.eval (restrictRaw φ τ) = true := by
  obtain ⟨σ, hσ, hagree⟩ := (CNF.eval_toThreeOccurrence_iff _ _).mp
    (eval_split_of_evalOne_raw hw hτ)
  refine (CNF.eval_congr fun v hv => ?_).trans hσ
  obtain ⟨o, ho, hfind, he⟩ := firstCopy hv
  simpa only [restrictRaw, restrictCopies, hfind, Option.elim, he] using
    (hagree o ho).symm

private theorem evalOne_readCompact {V : Type} [DecidableEq V] (raw : CNF V) (w : List Bool) :
    raw.compact.evalOne (readAssignment raw.compact.distinctVars w) =
      raw.evalOne (readAssignment raw.distinctVars w) := by
  calc
    _ = raw.evalOne (readAssignment raw.compact.distinctVars w ∘ raw.vars.idxOf) := by
      simp only [CNF.compact, CNF.evalOne_relabel, Function.comp_def]
    _ = _ := CNF.evalOne_congr fun _ h => CNF.getD_idxOf_distinctVars_compact raw w false h

private theorem evalOne_readCompiled (φ : CNF ℕ) (w : List Bool) :
    (toPositiveOneInExactThreeSATThree φ).evalOne
        (readAssignment (toPositiveOneInExactThreeSATThree φ).distinctVars w) =
      (compiledRaw φ).evalOne (readAssignment (compiledRaw φ).distinctVars w) :=
  evalOne_readCompact (compiledRaw φ) w

private theorem width_of_targetWitness {φ : CNF ℕ} {w : List Bool}
    (h : PositiveOneInExactThreeSATThree.modelWitness (toPositiveOneInExactThreeSATThree φ) w) :
    (φ.all fun c => decide (c.length ≤ 3)) = true := by
  have ht : toPositiveOneInExactThreeSATThree φ ∈ PositiveOneInExactThreeSATThree := by
    rw [← PositiveOneInExactThreeSATThree.searchDomain_modelWitness]
    exact ⟨w, h⟩
  simpa only [List.all_eq_true, decide_eq_true_eq] using
    ((mem_PositiveOneInExactThreeSATThree_toPositiveOneInExactThreeSATThree_iff φ).mp ht).1

private theorem modelWitness_toPositive {φ : CNF ℕ} {w : List Bool}
    (h : ThreeSAT.modelWitness φ w) :
    PositiveOneInExactThreeSATThree.modelWitness (toPositiveOneInExactThreeSATThree φ)
      (toPositiveWitness (φ, w)) := by
  let raw := compiledRaw φ
  let τ := extendRaw φ (readAssignment φ.distinctVars w)
  refine ⟨syntaxCheck_compiled _, ?_, ?_⟩
  · change (raw.distinctVars.map τ).length = raw.compact.distinctVars.length
    simp only [CNF.distinctVars_compact, List.length_map]
  · exact (evalOne_readCompiled φ _).trans
      ((CNF.evalOne_congr fun _ hv => readAssignment_map τ
        (CNF.mem_distinctVars.mpr hv)).trans (evalOne_extendRaw h.1 h.2.2))

private theorem modelWitness_ofPositive {φ : CNF ℕ} {w : List Bool}
    (h : PositiveOneInExactThreeSATThree.modelWitness (toPositiveOneInExactThreeSATThree φ) w) :
    ThreeSAT.modelWitness φ (ofPositiveWitness (φ, w)) := by
  let σ := restrictRaw φ (readAssignment (compiledRaw φ).distinctVars w)
  have hw := width_of_targetWitness h
  refine ⟨hw, by simp only [ofPositiveWitness, List.length_map], ?_⟩
  exact (CNF.eval_congr fun _ hv => readAssignment_map σ (CNF.mem_distinctVars.mpr hv)).trans
    (eval_restrictRaw hw ((evalOne_readCompiled φ w).symm.trans h.2.2))

private theorem mem_raw_of_mem_copy {φ : CNF ℕ}
    (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    {o : ℕ × ℕ × ℕ} (ho : o ∈ φ.occurrenceClauses.vars) :
    .inl (.inl (ThreeSATThree.numberCopy o)) ∈ (compiledRaw φ).vars := by
  apply CNF.PositiveExactOne.sourceVariable_mem_formula
  apply (CNF.FromSAT.inl_mem_vars_formula _ (width_toThreeSATThree φ) _).mpr
  rw [split_eq hw, CNF.vars_relabel]
  exact List.mem_map.2 ⟨o, mem_copy_iff.mpr ho, rfl⟩

private theorem ofPositive_toPositive {φ : CNF ℕ} {w : List Bool}
    (h : ThreeSAT.modelWitness φ w) : ofPositiveWitness (φ, toPositiveWitness (φ, w)) = w := by
  let σ := readAssignment φ.distinctVars w
  let raw := compiledRaw φ
  let τ := extendRaw φ σ
  calc
    ofPositiveWitness (φ, toPositiveWitness (φ, w)) = φ.distinctVars.map σ := by
      apply List.map_congr_left
      intro v hv
      obtain ⟨o, ho, hfind, he⟩ := firstCopy (CNF.mem_distinctVars.mp hv)
      simp only [restrictRaw, restrictCopies, hfind, Option.elim, toPositiveWitness]
      rw [readAssignment_map τ (CNF.mem_distinctVars.mpr (mem_raw_of_mem_copy h.1 ho))]
      change readCopy φ σ (ThreeSATThree.numberCopy o) = σ v
      rw [readCopy_numberCopy σ ho, he]
    _ = w := map_readAssignment φ.nodup_distinctVars h.2.1

private theorem toPositive_ofPositive {φ : CNF ℕ} {w : List Bool}
    (h : PositiveOneInExactThreeSATThree.modelWitness (toPositiveOneInExactThreeSATThree φ) w) :
    toPositiveWitness (φ, ofPositiveWitness (φ, w)) = w := by
  let raw := compiledRaw φ
  let τ := readAssignment raw.distinctVars w
  let σ := readAssignment φ.distinctVars (ofPositiveWitness (φ, w))
  have hw := width_of_targetWitness h
  have hτ : raw.evalOne τ = true := (evalOne_readCompiled φ w).symm.trans h.2.2
  have hν := evalOne_extendRaw hw (modelWitness_ofPositive h).2.2
  have hraw : ∀ v ∈ raw.vars, extendRaw φ σ v = τ v := by
    apply (CNF.PositiveExactOne.assignments_agree_iff hν hτ).mpr
    apply (CNF.FromSAT.assignments_agree_iff _ (width_toThreeSATThree φ) _ _
      (CNF.PositiveExactOne.evalOne_of_formula _ _ hν)
      (CNF.PositiveExactOne.evalOne_of_formula _ _ hτ)).mp
    intro n hn
    rw [split_eq hw, CNF.vars_relabel] at hn
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn
    have hv : o.1 ∈ φ.distinctVars := by
      rw [CNF.mem_distinctVars, ← CNF.map_fst_vars_occurrenceClauses]
      exact List.mem_map.2 ⟨o, mem_copy_iff.mp ho, rfl⟩
    change readCopy φ σ (ThreeSATThree.numberCopy o) = τ (.inl (.inl (ThreeSATThree.numberCopy o)))
    rw [readCopy_numberCopy σ (mem_copy_iff.mp ho)]
    change readAssignment φ.distinctVars (φ.distinctVars.map (restrictRaw φ τ)) o.1 = _
    rw [readAssignment_map _ hv]
    exact restrictCopies_eq (eval_split_of_evalOne_raw hw hτ) (mem_copy_iff.mp ho)
  have hl := h.2.1
  change w.length = raw.compact.distinctVars.length at hl
  have hlen : w.length = raw.distinctVars.length := by
    simpa only [CNF.distinctVars_compact, List.length_map] using hl
  calc
    toPositiveWitness (φ, ofPositiveWitness (φ, w)) = raw.distinctVars.map τ :=
      List.map_congr_left fun v hv => hraw v (CNF.mem_distinctVars.mp hv)
    _ = w := map_readAssignment raw.nodup_distinctVars hlen

/-! ### Timing certificates -/

/-- Original variable labels use binary, while the two occurrence positions use unary. -/
private abbrev encCopy := encProd encNat (encProd encUnary encUnary)

@[local fun_prop]
private theorem computableInPolyTime_readAssignment {A V : Type} [DecidableEq V]
    {input : A ↪ List Bool} {enc : V ↪ List Bool} {vars : A → List V} {word : A → List Bool}
    {value : A → V} (hv : ComputableInPolyTime vars input (encList enc))
    (hw : ComputableInPolyTime word input encBits) (ha : ComputableInPolyTime value input enc) :
    ComputableInPolyTime (fun a => readAssignment (vars a) (word a) (value a)) input encBool := by
  have hi := ComputableInPolyTime.idxOfWithInput hv ha
  exact (ComputableInPolyTime.listGetD false).comp (hw.prod hi)

@[local fun_prop]
private theorem computableInPolyTime_copyVars :
    ComputableInPolyTime (fun φ : CNF ℕ => φ.occurrenceClauses.vars) encCNF (encList encCopy) :=
  (CNF.computableInPolyTime_vars encCopy).comp (CNF.computableInPolyTime_occurrenceClauses encNat)

@[local fun_prop]
private theorem computableInPolyTime_readCopy :
    ComputableInPolyTime
      (fun p : (CNF ℕ × List Bool) × ℕ =>
        readCopy p.1.1 (readAssignment p.1.1.distinctVars p.1.2) p.2)
      (encProd encCNFWithBits encNat) encBool := by
  unfold readCopy
  fun_prop

private theorem computableInPolyTime_sourceAux {A V : Type}
    {input : A ↪ List Bool} {enc : V ↪ List Bool}
    {φ : A → CNF V} {σ : A → V → Bool}
    (hφ : ComputableInPolyTime φ input (encCNFOver enc))
    (hσ : ComputableInPolyTime (fun p : A × V => σ p.1 p.2) (encProd input enc) encBool) :
    ComputableInPolyTime
      (fun p : A × (ℕ × ℕ) => CNF.FromSAT.auxiliaryValue (σ p.1) ((φ p.1)[p.2.1]?.getD []) p.2.2)
      (encProd input (encProd encUnary encUnary)) encBool := by
  unfold CNF.FromSAT.auxiliaryValue CNF.FromSAT.sourceValue
  simp only [← List.getD_eq_getElem?_getD]
  have hval (k : ℕ) : ComputableInPolyTime
      (fun p : A × (ℕ × ℕ) => (((φ p.1).getD p.2.1 [])[k]?).elim false (Literal.eval (σ p.1)))
      (encProd input (encProd encUnary encUnary)) encBool := by
    apply ComputableInPolyTime.optionElimWithInput (encB := encProd enc encBool)
      (hfallback := ComputableInPolyTime.const false)
    · fun_prop
    · fun_prop [Literal.eval]
  have h₀ := hval 0
  have h₁ := hval 1
  have h₂ := hval 2
  fun_prop [CNF.ExactOneGadget.firstAux, CNF.ExactOneGadget.secondAux, CNF.ExactOneGadget.thirdAux,
    CNF.ExactOneGadget.fourthAux, CNF.ExactOneGadget.fifthAux]

private theorem computableInPolyTime_fromSATAssignment {A V : Type}
    {input : A ↪ List Bool} {enc : V ↪ List Bool}
    {φ : A → CNF V} {σ : A → V → Bool}
    (hφ : ComputableInPolyTime φ input (encCNFOver enc))
    (hσ : ComputableInPolyTime (fun p : A × V => σ p.1 p.2) (encProd input enc) encBool) :
    ComputableInPolyTime (fun p : A × CNF.FromSAT.Variable V => CNF.FromSAT.assignment (φ p.1)
      (σ p.1) p.2) (encProd input (CNF.FromSAT.encVariable enc)) encBool := by
  have he (p : A × CNF.FromSAT.Variable V) : CNF.FromSAT.assignment (φ p.1) (σ p.1) p.2 =
      p.2.elim (σ p.1)
        (fun u => CNF.FromSAT.auxiliaryValue (σ p.1) ((φ p.1)[u.1]?.getD []) u.2) := by
    rcases p.2 with _ | ⟨_, _⟩ <;> rfl
  rw [funext he, CNF.FromSAT.encVariable]
  exact ComputableInPolyTime.sumElimSnd (left := σ)
    (right := fun a u => CNF.FromSAT.auxiliaryValue (σ a) ((φ a)[u.1]?.getD []) u.2)
    (eb := encProd encUnary encUnary) hσ
    (computableInPolyTime_sourceAux hφ hσ)

private theorem computableInPolyTime_positiveExtend {A V : Type}
    {input : A ↪ List Bool} {enc : V ↪ List Bool}
    {φ : A → CNF V} {σ : A → V → Bool}
    (hφ : ComputableInPolyTime φ input (encCNFOver enc))
    (hσ : ComputableInPolyTime (fun p : A × V => σ p.1 p.2) (encProd input enc) encBool) :
    ComputableInPolyTime (fun p : A × CNF.PositiveExactOne.Variable V =>
      CNF.PositiveExactOne.extend (φ p.1) (σ p.1) p.2)
      (encProd input (CNF.PositiveExactOne.encVariable enc)) encBool := by
  have he (p : A × CNF.PositiveExactOne.Variable V) : CNF.PositiveExactOne.extend (φ p.1) (σ p.1)
      p.2 = p.2.elim (σ p.1) (fun u => if u.2 = 0 then
        ((((φ p.1)[u.1.1]?).bind fun c => c[u.1.2]?).map fun l => !σ p.1 l.1).getD false
      else u.2 == 3) := by
    rcases p.2 with _ | ⟨⟨_, _⟩, _⟩ <;> rfl
  rw [funext he, CNF.PositiveExactOne.encVariable]
  refine ComputableInPolyTime.sumElimSnd (left := σ) (right := fun a u => if u.2 = 0 then
    ((((φ a)[u.1.1]?).bind fun c => c[u.1.2]?).map fun l => !σ a l.1).getD false
    else u.2 == 3) (eb := encProd (encProd encUnary encUnary) encUnary)
    hσ ?_
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_compiledRaw :
    ComputableInPolyTime compiledRaw encCNF (encCNFOver (CNF.PositiveExactOneCompile.encVariable
      encNat)) :=
  (CNF.PositiveExactOneCompile.computableInPolyTime_rawFormula encNat).comp
    computableInPolyTime_toThreeSATThree

private theorem computableInPolyTime_toPositiveWitness :
    ComputableInPolyTime toPositiveWitness encCNFWithBits encBits := by
  unfold toPositiveWitness extendRaw
  apply ComputableInPolyTime.mapToBitsWithInput
  · exact (CNF.computableInPolyTime_distinctVars _).comp
      (computableInPolyTime_compiledRaw.comp (.fst _ _))
  · rw [CNF.PositiveExactOneCompile.encVariable]
    apply computableInPolyTime_positiveExtend (input := encCNFWithBits)
      (enc := CNF.FromSAT.encVariable encNat)
      (φ := fun p => CNF.FromSAT.formula (toThreeSATThree p.1))
      (σ := fun p => CNF.FromSAT.assignment (toThreeSATThree p.1)
        (readCopy p.1 (readAssignment p.1.distinctVars p.2)))
    · exact (CNF.FromSAT.computableInPolyTime_formula _).comp
        (computableInPolyTime_toThreeSATThree.comp (.fst _ _))
    · exact computableInPolyTime_fromSATAssignment
        (input := encCNFWithBits)
        (σ := fun p => readCopy p.1 (readAssignment p.1.distinctVars p.2))
        (computableInPolyTime_toThreeSATThree.comp (.fst _ _)) computableInPolyTime_readCopy

private theorem computableInPolyTime_ofPositiveWitness :
    ComputableInPolyTime ofPositiveWitness encCNFWithBits encBits := by
  unfold ofPositiveWitness restrictRaw restrictCopies
  refine ComputableInPolyTime.mapToBitsWithInput
    (SAT.computableInPolyTime_distinctVars.comp (.fst _ _)) ?_
  refine ComputableInPolyTime.optionElimWithInput (encB := encCopy) ?_ (.const false) ?_
  · exact ComputableInPolyTime.findWithInput (computableInPolyTime_copyVars.comp (by fun_prop))
      (by fun_prop)
  · apply computableInPolyTime_readAssignment
      (enc := CNF.PositiveExactOneCompile.encVariable encNat)
    · exact (CNF.computableInPolyTime_distinctVars _).comp
        (computableInPolyTime_compiledRaw.comp (by fun_prop))
    · fun_prop
    · fun_prop [CNF.PositiveExactOneCompile.encVariable, CNF.PositiveExactOne.encVariable,
        CNF.FromSAT.encVariable]

private def expandWord (x : CNF ℕ × List Bool) : CNF ℕ × List Bool :=
  (x.1, x.1.vars.map (readAssignment x.1.distinctVars x.2))

@[local fun_prop]
private theorem computableInPolyTime_expandWord :
    ComputableInPolyTime expandWord encCNFWithBits encCNFWithBits :=
  (ComputableInPolyTime.fst encCNF encBits).prod (ComputableInPolyTime.mapToBitsWithInput
    ((CNF.computableInPolyTime_vars encNat).comp (.fst _ _)) (by fun_prop))

private theorem modelWord_length_le {φ : CNF ℕ} {w : List Bool}
    (hw : w.length = φ.distinctVars.length) : w.length ≤ (encCNF φ).length := by
  rw [hw, CNF.length_distinctVars]
  exact φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)

/-- Canonical ordinary model words form a polynomially balanced search relation. -/
theorem ThreeSAT.modelWitness_mem_FNP : modelWitness ∈ FNP encCNF := by
  refine mem_FNP.2 ⟨⟨Polynomial.X, fun φ w h => ?_⟩,
    fun p => (p.1.all fun c => decide (c.length ≤ 3)) &&
      (p.2.length == p.1.numVars) && SAT.distinctVerifier p, by fun_prop, ?_⟩
  · simpa only [Polynomial.eval_X] using modelWord_length_le h.2.1
  · intro φ w
    simp only [modelWitness, CNF.length_distinctVars, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Canonical restricted exact-one model words form a polynomially balanced search relation. -/
theorem PositiveOneInExactThreeSATThree.modelWitness_mem_FNP : modelWitness ∈ FNP encCNF := by
  refine mem_FNP.2 ⟨⟨Polynomial.X, fun φ w h => ?_⟩,
    fun p => PositiveOneInExactThreeSATThree.syntaxCheck p.1 &&
      (p.2.length == p.1.numVars) && OneSAT.verifier (expandWord p), by fun_prop, ?_⟩
  · simpa only [Polynomial.eval_X] using modelWord_length_le h.2.1
  · intro φ w
    have he : OneSAT.verifier (expandWord (φ, w)) =
        φ.evalOne (fun v => w.getD (φ.distinctVars.idxOf v) false) :=
      CNF.evalOne_congr (fun _ hv => SAT.assignment_vars_map φ (readAssignment φ.distinctVars w) hv)
    simp only [modelWitness, CNF.length_distinctVars, Bool.and_eq_true, beq_iff_eq, he, and_assoc]

/-- The existing compiler and both directions of its canonical model bijection are
uniformly polynomial-time, including the inverse on every valid target word. -/
theorem polyTimeWitnessBijection_toPositiveOneInExactThreeSATThree :
    ComputableInPolyTime toPositiveOneInExactThreeSATThree encCNF encCNF ∧
    ComputableInPolyTime toPositiveWitness (encProd encCNF encBits) encBits ∧
    ComputableInPolyTime ofPositiveWitness (encProd encCNF encBits) encBits ∧
    (∀ φ w, ThreeSAT.modelWitness φ w →
      PositiveOneInExactThreeSATThree.modelWitness (toPositiveOneInExactThreeSATThree φ)
        (toPositiveWitness (φ, w)) ∧ ofPositiveWitness (φ, toPositiveWitness (φ, w)) = w) ∧
    (∀ φ w, PositiveOneInExactThreeSATThree.modelWitness (toPositiveOneInExactThreeSATThree φ) w →
      ThreeSAT.modelWitness φ (ofPositiveWitness (φ, w)) ∧
      toPositiveWitness (φ, ofPositiveWitness (φ, w)) = w) :=
  ⟨computableInPolyTime_toPositiveOneInExactThreeSATThree,
    computableInPolyTime_toPositiveWitness, computableInPolyTime_ofPositiveWitness,
    fun _ _ h => ⟨modelWitness_toPositive h, ofPositive_toPositive h⟩,
    fun _ _ h => ⟨modelWitness_ofPositive h, toPositive_ofPositive h⟩⟩

private example :
    ThreeSAT.modelWitness [] [] ∧
    PositiveOneInExactThreeSATThree.modelWitness (toPositiveOneInExactThreeSATThree []) [] ∧
    toPositiveWitness ([], []) = [] ∧ ofPositiveWitness ([], []) = [] :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨syntaxCheck_compiled _, rfl, rfl⟩, rfl, rfl⟩

private def repeatedSource : CNF ℕ := [[(2 ^ 100, true), (2 ^ 100, false)]]

private example :
    ThreeSAT.modelWitness repeatedSource [false] ∧
    ThreeSAT.modelWitness repeatedSource [true] ∧
    ¬ ThreeSAT.modelWitness repeatedSource [true, false] ∧
    let w₀ := toPositiveWitness (repeatedSource, [false])
    let w₁ := toPositiveWitness (repeatedSource, [true])
    let target := toPositiveOneInExactThreeSATThree repeatedSource
    PositiveOneInExactThreeSATThree.modelWitness target w₀ ∧
    PositiveOneInExactThreeSATThree.modelWitness target w₁ ∧
    ofPositiveWitness (repeatedSource, w₀) = [false] ∧
    ofPositiveWitness (repeatedSource, w₁) = [true] ∧ w₀ ≠ w₁ ∧
    ¬ PositiveOneInExactThreeSATThree.modelWitness target (false :: w₀) := by
  have h₀ : ThreeSAT.modelWitness repeatedSource [false] := ⟨rfl, rfl, rfl⟩
  have h₁ : ThreeSAT.modelWitness repeatedSource [true] := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, _, _, forward, _⟩ := polyTimeWitnessBijection_toPositiveOneInExactThreeSATThree
  obtain ⟨ht₀, hr₀⟩ := forward _ _ h₀
  obtain ⟨ht₁, hr₁⟩ := forward _ _ h₁
  refine ⟨h₀, h₁, fun h => (by decide : ¬ (2 : ℕ) = 1) h.2.1,
    ht₀, ht₁, hr₀, hr₁, ?_, ?_⟩
  · intro h
    have he := congrArg (fun w => ofPositiveWitness (repeatedSource, w)) h
    rw [hr₀, hr₁] at he
    cases he
  · intro h
    simpa only [ht₀.2.1, List.length_cons, Nat.succ_ne_self] using h.2.1

private def wideClause : Clause ℕ := [(0, true), (0, false), (0, true), (0, false)]

private example : CNF.Satisfiable ([wideClause] : CNF ℕ) :=
  ⟨fun _ => true, rfl⟩

private example (w : List Bool) :
    ¬ ThreeSAT.modelWitness [wideClause] w ∧
    ¬ PositiveOneInExactThreeSATThree.modelWitness
      (toPositiveOneInExactThreeSATThree [wideClause]) w := by
  have hnot : [wideClause] ∉ ThreeSAT := by
    intro h
    exact (by decide : ¬ wideClause.length ≤ 3) (h.1 wideClause (by simp))
  constructor
  · intro h
    apply hnot
    rw [← ThreeSAT.searchDomain_modelWitness]
    exact ⟨w, h⟩
  · intro h
    apply hnot
    rw [← mem_PositiveOneInExactThreeSATThree_toPositiveOneInExactThreeSATThree_iff,
      ← PositiveOneInExactThreeSATThree.searchDomain_modelWitness]
    exact ⟨w, h⟩

end Cslib.Complexity
