/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactOne
public import CslibFrontier.Logics.Propositional.CNF.ExactOne.Compile
public import CslibFrontier.Logics.Propositional.CNF.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time exact-one encoding

The ordinary CNF encoding of exact-one semantics enumerates pairs of literal positions. Its
construction is polynomial-time under the existing list and literal encodings. This is a
semantic bridge, separate from the positive exact-three reduction.

## Main results

* `Clause.computableInPolyTime_oneEncoding`: encode one exact-one clause.
* `CNF.computableInPolyTime_oneEncoding`: encode an exact-one formula.
* `PositiveExactOneCompile.computableInPolyTime_extendAssignment`: extend an assignment through
  the two local clause replacements.

## References

These are original computational certificates for the existing positional encoding.
-/

@[expose] public section

namespace Cslib.Logic.PL

open Turing.MultiTapeTM

variable {V : Type}

/-- The positional pair clauses can be emitted in polynomial time. -/
@[fun_prop]
theorem Clause.computableInPolyTime_atMostOneOccurrences (enc : V ↪ List Bool) :
    ComputableInPolyTime (Clause.atMostOneOccurrences (V := V))
      (encClause enc) (encCNFOver enc) := by
  rw [funext Clause.atMostOneOccurrences_eq_flatMap]
  fun_prop

/-- Exact-one clause encoding is polynomial-time for any fixed variable encoding. -/
@[fun_prop]
theorem Clause.computableInPolyTime_oneEncoding (enc : V ↪ List Bool) :
    ComputableInPolyTime (Clause.oneEncoding (V := V))
      (encClause enc) (encCNFOver enc) := by
  unfold Clause.oneEncoding
  fun_prop

/-- Exact-one formula encoding is polynomial-time for any fixed variable encoding. -/
@[fun_prop]
theorem CNF.computableInPolyTime_oneEncoding (enc : V ↪ List Bool) :
    ComputableInPolyTime (CNF.oneEncoding (V := V))
      (encCNFOver enc) (encCNFOver enc) := by
  unfold CNF.oneEncoding
  fun_prop

end Cslib.Logic.PL

namespace Cslib.Logic.PL.CNF.FromSAT

open Turing.MultiTapeTM

variable {V : Type}

/-- Source labels retain their encoding; local clause and slot indices are unary. -/
def encVariable (enc : V ↪ List Bool) : Variable V ↪ List Bool :=
  encSum enc (encProd encUnary encUnary)

private def selectedLiteral (i k : ℕ) (c : Clause V) : Literal (Variable V) :=
  if k < c.length then (c.map lift).getD k (padding 0 0) else padding i k

private theorem clause_eq_selected (i : ℕ) (c : Clause V) :
    clause i c = core i (selectedLiteral i 0 c) (selectedLiteral i 1 c)
      (selectedLiteral i 2 c) ++
      (if c.length < 1 then forcePadding i 0 else []) ++
      (if c.length < 2 then forcePadding i 1 else []) ++
      (if c.length < 3 then forcePadding i 2 else []) := by
  rcases c with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩ <;>
    simp [clause, selectedLiteral, List.getD]

@[local fun_prop]
private theorem computableInPolyTime_aux {α : Type} {encA : α ↪ List Bool}
    (enc : V ↪ List Bool) {i : α → ℕ} (k : ℕ) (hi : ComputableInPolyTime i encA encUnary) :
    ComputableInPolyTime (fun a => aux (V := V) (i a) k) encA (encVariable enc) := by
  unfold aux encVariable
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_selectedLiteral (enc : V ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Clause V => selectedLiteral p.1 k p.2)
      (encProd encUnary (encList (encProd enc encBool)))
      (encProd (encVariable enc) encBool) := by
  fun_prop [lift, padding, aux, selectedLiteral]

attribute [local irreducible] encVariable

@[local fun_prop]
private theorem computableInPolyTime_core (enc : V ↪ List Bool) :
    ComputableInPolyTime
      (fun p : ℕ × Literal (Variable V) × Literal (Variable V) × Literal (Variable V) =>
        core p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd (encProd (encVariable enc) encBool)
        (encProd (encProd (encVariable enc) encBool) (encProd (encVariable enc) encBool))))
      (encList (encList (encProd (encVariable enc) encBool))) := by
  unfold core ExactOneGadget.disjunctionClauses Std.Internal.Sat.Literal.negate
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_forcePadding (enc : V ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (fun i : ℕ => forcePadding (V := V) i k) encUnary
      (encList (encList (encProd (encVariable enc) encBool))) := by
  unfold forcePadding ExactOneGadget.forceFalseClauses
  fun_prop

/-- One ordinary-clause replacement is native polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_clause (enc : V ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × Clause V => clause p.1 p.2)
      (encProd encUnary (encClause enc)) (encCNFOver (encVariable enc)) := by
  rw [funext fun p : ℕ × Clause V => clause_eq_selected p.1 p.2]
  polytime

/-- The ordinary clause replacements are polynomial-time under the original label encoding. -/
@[fun_prop]
theorem computableInPolyTime_formula (enc : V ↪ List Bool) :
    ComputableInPolyTime (formula (V := V))
      (encCNFOver enc) (encCNFOver (encVariable enc)) := by
  unfold formula
  fun_prop

end Cslib.Logic.PL.CNF.FromSAT

namespace Cslib.Logic.PL.CNF.PositiveExactOne

open Turing.MultiTapeTM

variable {V : Type}

/-- Source labels retain their encoding; clause, literal, and auxiliary positions are unary. -/
def encVariable (enc : V ↪ List Bool) : Variable V ↪ List Bool :=
  encSum enc (encProd (encProd encUnary encUnary) encUnary)

@[local fun_prop]
private theorem computableInPolyTime_inl {α : Type} {encA : α ↪ List Bool}
    (enc : V ↪ List Bool) {f : α → V} (hf : ComputableInPolyTime f encA enc) :
    ComputableInPolyTime (fun a => (Sum.inl (f a) : Variable V)) encA (encVariable enc) := by
  unfold encVariable
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_auxiliary {α : Type} {encA : α ↪ List Bool}
    (enc : V ↪ List Bool) {i j : α → ℕ} (k : ℕ)
    (hi : ComputableInPolyTime i encA encUnary) (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun a => auxiliary (V := V) (i a) (j a) k) encA (encVariable enc) := by
  unfold auxiliary encVariable
  fun_prop

attribute [local irreducible] encVariable

private theorem computableInPolyTime_positiveLiteral (enc : V ↪ List Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × Clause V) × (Literal V × ℕ) => positiveLiteral p.1.1 p.2.2 p.2.1)
      (encProd (encProd encUnary (encList (encProd enc encBool)))
        (encProd (encProd enc encBool) encUnary))
      (encProd (encVariable enc) encBool) := by
  unfold positiveLiteral
  fun_prop

private theorem computableInPolyTime_complementBlock (enc : V ↪ List Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × Clause V) × (Literal V × ℕ) => complementBlock p.1.1 p.2.2 p.2.1)
      (encProd (encProd encUnary (encList (encProd enc encBool)))
        (encProd (encProd enc encBool) encUnary))
      (encList (encList (encProd (encVariable enc) encBool))) := by
  unfold complementBlock ExactOneGadget.complementClauses ExactOneGadget.forceFalseClauses
  fun_prop

private theorem computableInPolyTime_clauseClauses (enc : V ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × Clause V => clauseClauses p.1 p.2)
      (encProd encUnary (encList (encProd enc encBool)))
      (encList (encList (encProd (encVariable enc) encBool))) := by
  have _ := computableInPolyTime_positiveLiteral enc
  have _ := computableInPolyTime_complementBlock enc
  polytime [clauseClauses]

/-- Eliminating all negative occurrences is native polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_formula (enc : V ↪ List Bool) :
    ComputableInPolyTime (formula (V := V))
      (encCNFOver enc) (encCNFOver (encVariable enc)) := by
  have _ := computableInPolyTime_clauseClauses enc
  polytime [formula]

end Cslib.Logic.PL.CNF.PositiveExactOne

namespace Cslib.Logic.PL.CNF.PositiveExactOneCompile

open Turing.MultiTapeTM

variable {V : Type}

/-- The two local auxiliary families use unary indices and retain the source label encoding. -/
def encVariable (enc : V ↪ List Bool) : Variable V ↪ List Bool :=
  PositiveExactOne.encVariable (FromSAT.encVariable enc)

/-- Composing the two local replacements is native polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_rawFormula (enc : V ↪ List Bool) :
    ComputableInPolyTime (rawFormula (V := V))
      (encCNFOver enc) (encCNFOver (encVariable enc)) :=
  (PositiveExactOne.computableInPolyTime_formula (FromSAT.encVariable enc)).comp
    (FromSAT.computableInPolyTime_formula enc)

private theorem computableInPolyTime_sourceAux {A : Type}
    {input : A ↪ List Bool} {enc : V ↪ List Bool}
    {φ : A → CNF V} {σ : A → V → Bool}
    (hφ : ComputableInPolyTime φ input (encCNFOver enc))
    (hσ : ComputableInPolyTime (fun p : A × V => σ p.1 p.2) (encProd input enc) encBool) :
    ComputableInPolyTime
      (fun p : A × (ℕ × ℕ) => FromSAT.auxiliaryValue (σ p.1) ((φ p.1)[p.2.1]?.getD []) p.2.2)
      (encProd input (encProd encUnary encUnary)) encBool := by
  unfold FromSAT.auxiliaryValue FromSAT.sourceValue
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
  fun_prop [ExactOneGadget.firstAux, ExactOneGadget.secondAux, ExactOneGadget.thirdAux,
    ExactOneGadget.fourthAux, ExactOneGadget.fifthAux]

private theorem computableInPolyTime_fromSATAssignment {A : Type}
    {input : A ↪ List Bool} {enc : V ↪ List Bool}
    {φ : A → CNF V} {σ : A → V → Bool}
    (hφ : ComputableInPolyTime φ input (encCNFOver enc))
    (hσ : ComputableInPolyTime (fun p : A × V => σ p.1 p.2) (encProd input enc) encBool) :
    ComputableInPolyTime (fun p : A × FromSAT.Variable V => FromSAT.assignment (φ p.1)
      (σ p.1) p.2) (encProd input (FromSAT.encVariable enc)) encBool := by
  have he (p : A × FromSAT.Variable V) : FromSAT.assignment (φ p.1) (σ p.1) p.2 =
      p.2.elim (σ p.1)
        (fun u => FromSAT.auxiliaryValue (σ p.1) ((φ p.1)[u.1]?.getD []) u.2) := by
    rcases p.2 with _ | ⟨_, _⟩ <;> rfl
  rw [funext he, FromSAT.encVariable]
  exact ComputableInPolyTime.sumElimSnd (left := σ)
    (right := fun a u => FromSAT.auxiliaryValue (σ a) ((φ a)[u.1]?.getD []) u.2)
    (eb := encProd encUnary encUnary) hσ
    (computableInPolyTime_sourceAux hφ hσ)

private theorem computableInPolyTime_positiveExtend {A : Type}
    {input : A ↪ List Bool} {enc : V ↪ List Bool}
    {φ : A → CNF V} {σ : A → V → Bool}
    (hφ : ComputableInPolyTime φ input (encCNFOver enc))
    (hσ : ComputableInPolyTime (fun p : A × V => σ p.1 p.2) (encProd input enc) encBool) :
    ComputableInPolyTime (fun p : A × PositiveExactOne.Variable V =>
      PositiveExactOne.extend (φ p.1) (σ p.1) p.2)
      (encProd input (PositiveExactOne.encVariable enc)) encBool := by
  have he (p : A × PositiveExactOne.Variable V) : PositiveExactOne.extend (φ p.1) (σ p.1)
      p.2 = p.2.elim (σ p.1) (fun u => if u.2 = 0 then
        ((((φ p.1)[u.1.1]?).bind fun c => c[u.1.2]?).map fun l => !σ p.1 l.1).getD false
      else u.2 == 3) := by
    rcases p.2 with _ | ⟨⟨_, _⟩, _⟩ <;> rfl
  rw [funext he, PositiveExactOne.encVariable]
  refine ComputableInPolyTime.sumElimSnd (left := σ) (right := fun a u => if u.2 = 0 then
    ((((φ a)[u.1.1]?).bind fun c => c[u.1.2]?).map fun l => !σ a l.1).getD false
    else u.2 == 3) (eb := encProd (encProd encUnary encUnary) encUnary)
    hσ ?_
  have hread : ComputableInPolyTime (fun p : A × ((ℕ × ℕ) × ℕ) =>
      ((((φ p.1)[p.2.1.1]?).bind fun c => c[p.2.1.2]?).map fun l => !σ p.1 l.1).getD false)
      (encProd input (encProd (encProd encUnary encUnary) encUnary)) encBool := by
    refine ComputableInPolyTime.optionGetDWithInput ?_ (.const false)
    refine ComputableInPolyTime.optionMapWithInput (encB := encProd enc encBool) ?_ (by fun_prop)
    exact ComputableInPolyTime.optionBindWithInput (encB := encClause enc)
      (.getElem? (hφ.comp (.fst _ _)) (by fun_prop)) (.getElem? (.snd _ _) (by fun_prop))
  fun_prop

/-- Computing an extended variable's bit is native polynomial-time when the source formula
and source assignment bits are polynomial-time computable. -/
theorem computableInPolyTime_extendAssignment {A : Type}
    {input : A ↪ List Bool} {enc : V ↪ List Bool}
    {φ : A → CNF V} {σ : A → V → Bool}
    (hφ : ComputableInPolyTime φ input (encCNFOver enc))
    (hσ : ComputableInPolyTime (fun p : A × V => σ p.1 p.2) (encProd input enc) encBool) :
    ComputableInPolyTime (fun p : A × Variable V => extendAssignment (φ p.1) (σ p.1) p.2)
      (encProd input (encVariable enc)) encBool := by
  unfold extendAssignment encVariable
  exact computableInPolyTime_positiveExtend
    (σ := fun a => FromSAT.assignment (φ a) (σ a))
    ((FromSAT.computableInPolyTime_formula enc).comp hφ)
    (computableInPolyTime_fromSATAssignment hφ hσ)

/-- Compact output labels are computed as bounded unary ranks, then encoded in binary. -/
@[fun_prop]
theorem computableInPolyTime_formula [DecidableEq V] (enc : V ↪ List Bool) :
    ComputableInPolyTime (formula (V := V))
      (encCNFOver enc) (encCNFOver encNat) := by
  change ComputableInPolyTime (fun φ => (rawFormula φ).compact) _ _
  simpa only [CNF.relabel_id] using (by polytime : ComputableInPolyTime
    (fun φ : CNF V => (rawFormula φ).compact.relabel id)
    (encCNFOver enc) (encCNFOver encNat))

end Cslib.Logic.PL.CNF.PositiveExactOneCompile
