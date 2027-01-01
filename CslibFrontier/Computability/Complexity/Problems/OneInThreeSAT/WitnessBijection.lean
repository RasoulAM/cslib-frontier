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
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT.ModelWitness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.CopyReadback
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Logics.Propositional.CNF.ExactOne.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time witness bijection for positive exact-one SAT

A witness has exactly one bit for each occurring variable, ordered by first occurrence.
Both maps take the original formula as well as a witness word.

In contrast, `ThreeSAT.npRelation` indexes bits by literal occurrence and pads certificates
to the encoded formula length. The verifier reads only the first occurrence of each variable,
so changing bits at later occurrences or in the padding can leave the assignment unchanged.
`LevinReduction` requires both maps to preserve witness validity, not to be inverse on
witness words. The canonical words here give one word per satisfying assignment on the
occurring variables.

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
open SAT (readAssignment readAssignment_map computableInPolyTime_readAssignment)
open ThreeSATThree (eval_extendCopies exists_find?_copy_eq_some extendCopies
  extendCopies_numberCopy mem_copy_iff restrictCopies restrictCopies_eq
  toThreeSATThree_eq_relabel)

private theorem map_readAssignment {V : Type} [DecidableEq V] {vars : List V} (hv : vars.Nodup)
    {w : List Bool} (hw : w.length = vars.length) : vars.map (readAssignment vars w) = w :=
  Cslib.ForMathlib.List.map_getD_idxOf hv hw false

/-- An exact-one satisfying assignment for a positive exact-three CNF with occurrence bound
three, in first-occurrence variable order with exactly one bit per occurring variable. -/
@[expose] def PositiveOneInExactThreeSATThree.modelWitness (φ : CNF ℕ) (w : List Bool) : Prop :=
  PositiveOneInExactThreeSATThree.syntaxCheck φ = true ∧
    w.length = φ.distinctVars.length ∧
      φ.evalOne (readAssignment φ.distinctVars w) = true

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

private abbrev compiledRaw (φ : CNF ℕ) :=
  CNF.PositiveExactOneCompile.rawFormula (toThreeSATThree φ)

private def extendRaw (φ : CNF ℕ) (σ : ℕ → Bool) : CNF.PositiveExactOneCompile.Variable ℕ → Bool :=
  CNF.PositiveExactOneCompile.extendAssignment (toThreeSATThree φ) (extendCopies φ σ)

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

private theorem evalOne_extendRaw {φ : CNF ℕ} (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    {σ : ℕ → Bool} (hσ : φ.eval σ = true) :
    (compiledRaw φ).evalOne (extendRaw φ σ) = true :=
  (CNF.PositiveExactOneCompile.evalOne_rawFormula_extendAssignment _ _
    (width_toThreeSATThree φ)).trans (eval_extendCopies hw hσ)

private theorem eval_split_of_evalOne_raw {φ : CNF ℕ}
    (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    {τ : CNF.PositiveExactOneCompile.Variable ℕ → Bool}
    (hτ : (compiledRaw φ).evalOne τ = true) :
    φ.toThreeOccurrence.eval (fun o => τ (.inl (.inl (ThreeSATThree.numberCopy o)))) = true := by
  have h := CNF.PositiveExactOneCompile.eval_source_of_rawFormula hτ
  rwa [toThreeSATThree_eq_relabel hw, CNF.eval_relabel] at h

private theorem eval_restrictRaw {φ : CNF ℕ} (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    {τ : CNF.PositiveExactOneCompile.Variable ℕ → Bool}
    (hτ : (compiledRaw φ).evalOne τ = true) : φ.eval (restrictRaw φ τ) = true :=
  ThreeSATThree.eval_restrictCopies (eval_split_of_evalOne_raw hw hτ)

private theorem evalOne_readCompiled (φ : CNF ℕ) (w : List Bool) :
    (toPositiveOneInExactThreeSATThree φ).evalOne
        (readAssignment (toPositiveOneInExactThreeSATThree φ).distinctVars w) =
      (compiledRaw φ).evalOne (readAssignment (compiledRaw φ).distinctVars w) :=
  CNF.evalOne_compact_readWord (compiledRaw φ) w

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
  apply CNF.PositiveExactOneCompile.sourceVariable_mem_rawFormula (width_toThreeSATThree φ)
  rw [toThreeSATThree_eq_relabel hw, CNF.vars_relabel]
  exact List.mem_map.2 ⟨o, mem_copy_iff.mpr ho, rfl⟩

private theorem ofPositive_toPositive {φ : CNF ℕ} {w : List Bool}
    (h : ThreeSAT.modelWitness φ w) : ofPositiveWitness (φ, toPositiveWitness (φ, w)) = w := by
  let σ := readAssignment φ.distinctVars w
  let τ := extendRaw φ σ
  calc
    ofPositiveWitness (φ, toPositiveWitness (φ, w)) = φ.distinctVars.map σ := by
      apply List.map_congr_left
      intro v hv
      obtain ⟨o, ho, hfind, he⟩ := exists_find?_copy_eq_some (CNF.mem_distinctVars.mp hv)
      simp only [restrictRaw, restrictCopies, hfind, Option.elim, toPositiveWitness]
      rw [readAssignment_map τ (CNF.mem_distinctVars.mpr (mem_raw_of_mem_copy h.1 ho))]
      change extendCopies φ σ (ThreeSATThree.numberCopy o) = σ v
      rw [extendCopies_numberCopy σ ho, he]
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
    rw [toThreeSATThree_eq_relabel hw, CNF.vars_relabel] at hn
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn
    have hv : o.1 ∈ φ.distinctVars := by
      rw [CNF.mem_distinctVars, ← CNF.map_fst_vars_occurrenceClauses]
      exact List.mem_map.2 ⟨o, mem_copy_iff.mp ho, rfl⟩
    change extendCopies φ σ (ThreeSATThree.numberCopy o) =
      τ (.inl (.inl (ThreeSATThree.numberCopy o)))
    rw [extendCopies_numberCopy σ (mem_copy_iff.mp ho)]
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

attribute [local fun_prop] computableInPolyTime_readAssignment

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
  · refine CNF.PositiveExactOneCompile.computableInPolyTime_extendAssignment
      (σ := fun x => extendCopies x.1 (readAssignment x.1.distinctVars x.2))
      (computableInPolyTime_toThreeSATThree.comp (.fst _ _)) ?_
    refine ThreeSATThree.computableInPolyTime_extendCopies (by fun_prop) (.snd _ _) ?_
    exact computableInPolyTime_readAssignment
      (SAT.computableInPolyTime_distinctVars.comp (by fun_prop)) (by fun_prop) (.snd _ _)

private theorem computableInPolyTime_ofPositiveWitness :
    ComputableInPolyTime ofPositiveWitness encCNFWithBits encBits := by
  polytime [ofPositiveWitness, restrictRaw, restrictCopies]

private def expandWord (x : CNF ℕ × List Bool) : CNF ℕ × List Bool :=
  (x.1, x.1.vars.map (readAssignment x.1.distinctVars x.2))

@[local fun_prop]
private theorem computableInPolyTime_expandWord :
    ComputableInPolyTime expandWord encCNFWithBits encCNFWithBits := by
  polytime [expandWord]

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
        φ.evalOne (readAssignment φ.distinctVars w) :=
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
