/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeOccurrence.PolyTime

/-!
# Assignment transport through the 3SAT occurrence splitter

## Main results

* `ThreeSATThree.restrictCopies` reads each original variable at its first literal occurrence.
* `ThreeSATThree.eval_restrictCopies` proves satisfaction of the original formula: the split
  formula's implication cycles force every other copy of the variable to agree.
* `ThreeSATThree.computableInPolyTime_restrictCopies` certifies the finite copy search and lookup.
* `ThreeSATThree.extendCopies` assigns each numbered copy its original variable's bit.
* `ThreeSATThree.eval_extendCopies` and `ThreeSATThree.computableInPolyTime_extendCopies` prove
  that this assignment satisfies the split formula and is polynomial-time to compute.

## References

These are assignment transport lemmas for the existing occurrence splitter `toThreeSATThree`.
-/

public section

namespace Cslib.Complexity.ThreeSATThree

open Cslib.Logic.PL Turing.MultiTapeTM

/-- For a width-three input the splitter relabels the occurrence clauses and implication cycles. -/
theorem toThreeSATThree_eq_relabel {φ : CNF ℕ}
    (hw : (φ.all fun c => decide (c.length ≤ 3)) = true) :
    toThreeSATThree φ = φ.toThreeOccurrence.relabel numberCopy := by
  simp only [toThreeSATThree, ite_eq_left hw]

/-- The first-occurrence search returns a matching copy of an occurring original variable. -/
theorem exists_find?_copy_eq_some {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) :
    ∃ o ∈ φ.occurrenceClauses.vars,
      (φ.occurrenceClauses.vars.find? fun p => p.1 == v) = some o ∧ o.1 = v := by
  apply List.find?_of_mem_map
  rwa [CNF.map_fst_vars_occurrenceClauses]

/-- The splitter's implication cycles introduce no variables beyond the original copies. -/
theorem mem_copy_iff {φ : CNF ℕ} {o : ℕ × ℕ × ℕ} :
    o ∈ φ.toThreeOccurrence.vars ↔ o ∈ φ.occurrenceClauses.vars := by
  simp only [← List.count_pos_iff, CNF.count_vars_toThreeOccurrence]
  omega

/-- Read an original variable from its first occurrence's copy, or `false` if it does not occur. -/
@[expose] def restrictCopies (φ : CNF ℕ) (τ : (ℕ × ℕ × ℕ) → Bool) (v : ℕ) : Bool :=
  (φ.occurrenceClauses.vars.find? fun o => o.1 == v).elim false τ

/-- All occurring copies agree with readback from a satisfying split assignment. -/
theorem restrictCopies_eq {φ : CNF ℕ} {τ : (ℕ × ℕ × ℕ) → Bool}
    (hτ : φ.toThreeOccurrence.eval τ = true) {o : ℕ × ℕ × ℕ}
    (ho : o ∈ φ.occurrenceClauses.vars) : restrictCopies φ τ o.1 = τ o := by
  have hv : o.1 ∈ φ.vars := by
    rw [← CNF.map_fst_vars_occurrenceClauses]
    exact List.mem_map.2 ⟨o, ho, rfl⟩
  obtain ⟨p, hp, hfind, he⟩ := exists_find?_copy_eq_some hv
  simpa only [restrictCopies, hfind, Option.elim] using
    CNF.copies_agree hτ hp ho he

/-- Reading a satisfying assignment of the split formula satisfies the original CNF. -/
theorem eval_restrictCopies {φ : CNF ℕ} {τ : (ℕ × ℕ × ℕ) → Bool}
    (hτ : φ.toThreeOccurrence.eval τ = true) : φ.eval (restrictCopies φ τ) = true := by
  have h := hτ
  simp only [CNF.toThreeOccurrence, CNF.eval_append, Bool.and_eq_true] at h
  rw [← CNF.eval_occurrenceClauses]
  exact (CNF.eval_congr fun _ ho => restrictCopies_eq hτ ho).trans h.1

/-- A split copy uses a binary original label and two unary occurrence positions. -/
abbrev encCopy := encProd encNat (encProd encUnary encUnary)

/-- The list searched by copy readback is produced in polynomial time. -/
private theorem computableInPolyTime_copyVars :
    ComputableInPolyTime (fun φ : CNF ℕ => φ.occurrenceClauses.vars) encCNF (encList encCopy) :=
  (CNF.computableInPolyTime_vars encCopy).comp (CNF.computableInPolyTime_occurrenceClauses encNat)

/-- Readback is polynomial-time whenever computing the copy's bit is polynomial-time. -/
theorem computableInPolyTime_restrictCopies {A : Type}
    {input : A ↪ List Bool} {φ : A → CNF ℕ} {v : A → ℕ} {τ : A → (ℕ × ℕ × ℕ) → Bool}
    (hφ : ComputableInPolyTime φ input encCNF) (hv : ComputableInPolyTime v input encNat)
    (hτ : ComputableInPolyTime (fun p : A × (ℕ × ℕ × ℕ) => τ p.1 p.2)
      (encProd input encCopy) encBool) :
    ComputableInPolyTime (fun a => restrictCopies (φ a) (τ a) (v a)) input encBool := by
  unfold restrictCopies
  refine ComputableInPolyTime.optionElimWithInput (encB := encCopy) ?_ (.const false) hτ
  exact ComputableInPolyTime.findWithInput (computableInPolyTime_copyVars.comp hφ)
    (by fun_prop [encCopy])

/-- Give a numbered copy its original variable's bit, or `false` if the number is not used. -/
@[expose] def extendCopies (φ : CNF ℕ) (τ : ℕ → Bool) (v : ℕ) : Bool :=
  (φ.occurrenceClauses.vars.find? fun o => numberCopy o == v).elim false fun o => τ o.1

/-- Every occurring copy gets the bit of the source variable it represents. -/
theorem extendCopies_numberCopy {φ : CNF ℕ} (τ : ℕ → Bool) {o : ℕ × ℕ × ℕ}
    (ho : o ∈ φ.occurrenceClauses.vars) : extendCopies φ τ (numberCopy o) = τ o.1 := by
  obtain ⟨p, _, hfind, hp⟩ := List.find?_of_mem_map
    (List.mem_map.mpr ⟨o, ho, (rfl : numberCopy o = numberCopy o)⟩)
  simp only [extendCopies, hfind, Option.elim, numberCopy_injective hp]

/-- Copying source values satisfies the numbered occurrence clauses and implication cycles. -/
theorem eval_extendCopies {φ : CNF ℕ} {τ : ℕ → Bool}
    (hw : (φ.all fun c => decide (c.length ≤ 3)) = true)
    (hτ : φ.eval τ = true) :
    (toThreeSATThree φ).eval (extendCopies φ τ) = true := by
  rw [toThreeSATThree_eq_relabel hw, CNF.eval_relabel]
  exact (CNF.eval_toThreeOccurrence_iff φ _).mpr
    ⟨τ, hτ, fun _ ho => (extendCopies_numberCopy τ ho).symm⟩

/-- The extension is polynomial-time by searching the list of numbered copies, without
enumerating the potentially much larger interval of binary labels. -/
theorem computableInPolyTime_extendCopies {A : Type}
    {input : A ↪ List Bool} {φ : A → CNF ℕ} {v : A → ℕ} {τ : A → ℕ → Bool}
    (hφ : ComputableInPolyTime φ input encCNF) (hv : ComputableInPolyTime v input encNat)
    (hτ : ComputableInPolyTime (fun p : A × ℕ => τ p.1 p.2)
      (encProd input encNat) encBool) :
    ComputableInPolyTime (fun a => extendCopies (φ a) (τ a) (v a)) input encBool := by
  unfold extendCopies
  refine ComputableInPolyTime.optionElimWithInput (encB := encCopy) ?_ (.const false) ?_
  · exact ComputableInPolyTime.findWithInput (computableInPolyTime_copyVars.comp hφ)
      (by fun_prop [encCopy])
  · exact hτ.comp ((ComputableInPolyTime.fst _ _).prod (by fun_prop [encCopy]))

end Cslib.Complexity.ThreeSATThree
