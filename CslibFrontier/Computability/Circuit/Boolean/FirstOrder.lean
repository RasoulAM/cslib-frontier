/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.AtomSpec
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Logics.FirstOrder.Interpretation
import CslibFrontier.Computability.Circuit.Simps

/-!
# First-order model checking in constant depth

A structure for a relational first-order language `L` on the universe `Fin n` is determined by the
truth values of its atomic facts `R(a₁, …, aₗ)` (`Cslib.Logic.FO.Atom`, `Cslib.Logic.FO.Model`), and
every structure with `n` elements is isomorphic to one of these through an enumeration
(`Cslib.Logic.FO.realize_iff_atomsOf`). Expanding each universal quantifier into a conjunction over
the `n` elements turns a first-order formula into a formula of negations and unbounded fan-in
conjunctions and disjunctions over the atomic facts (`ModelChecking.toUnbounded`), which computes
whether the structure satisfies it (`ModelChecking.eval_toUnbounded`). Its depth is bounded
independently of `n` (`ModelChecking.depth_toUnbounded_le`) and its size is polynomial in `n`
(`ModelChecking.size_toUnbounded_le`).

Each relation atom can read an input wire or be a fixed Boolean constant. The compiler needs no
enumeration of the whole signature, even when there are infinitely many numerical predicates.
`ModelChecking.relationalSpec` reads all atomic facts from the input, while `ModelChecking.sumSpec`
reads only the input vocabulary and fixes the numerical relations for the given universe size.
This is the formula-expansion argument for the nonuniform upper bound from first-order logic to
AC⁰ [Immerman, Chapter 5][Immerman1999],
[Barrington, Immerman and Straubing][BarringtonImmermanStraubing1990]. The bounds here are in
`n`, not the input length: with only relation tables as inputs, a positive-arity input relation
ensures that the number of bits grows with `n`.

Sentences are those of Mathlib's model theory (`FirstOrder.Language.Sentence`), and the statements
are about structures rather than an encoding of structures as bit strings.
The canonical ordered extension, including genuine `0`, `1`, and `max` constants and hardwired
`≤` and `BIT`, is in `CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered`.

## Main definitions

Atomic facts `Cslib.Logic.FO.Atom`, models `Cslib.Logic.FO.Model`, and `Cslib.Logic.FO.atomsOf`
are provided by `CslibFrontier.Logics.FirstOrder.Atom`.

* `Cslib.Circuits.Boolean.ModelChecking.constUnbounded`,
  `Cslib.Circuits.Boolean.ModelChecking.toUnbounded`: a Boolean constant and a first-order formula
  as formulas over the unbounded fan-in basis.
* `Cslib.Circuits.Boolean.ModelChecking.foDepth`,
  `Cslib.Circuits.Boolean.ModelChecking.foSize`: depth and node count of a first-order formula.

## Main results

* `Cslib.Circuits.Boolean.ModelChecking.eval_toUnbounded`: the compiled formula decides
  realization on any structure whose relations agree with the wiring and input.
* `Cslib.Circuits.Boolean.ModelChecking.exists_formula_realize_structure`: every first-order
  sentence is decided on the structures with `n` elements by unbounded fan-in formulas of constant
  depth and polynomial size.
* `Cslib.Circuits.Boolean.ModelChecking.leafSize_toUnbounded_le`: the formulas have polynomially
  many leaves.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999]
* [D. A. M. Barrington, N. Immerman, H. Straubing, *On uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.ModelChecking

open FirstOrder FirstOrder.Language
open Cslib.Logic.FO (Atom Model atomStructure atomsOf realize_iff_atomsOf termVar realize_termVar)

variable {L : Language} [L.IsRelational] {n N : ℕ}

/-- The constant `b` as a formula over the unbounded fan-in basis. -/
def constUnbounded (b : Bool) : Formula Unbounded.signature N :=
  if b then .gate (.and 0) Fin.elim0 else .gate (.or 0) Fin.elim0

/-- `constUnbounded b` evaluates to `b` on every input. -/
@[simp] theorem eval_constUnbounded (b : Bool) (y : Fin N → Bool) :
    (constUnbounded b).eval Unbounded.interpretation y = b := by
  cases b <;> simp [constUnbounded]

/-! ### The compiled connectives

Both the relational compiler below and the ordered one
(`CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered`) compile atomic facts to inputs
or constants, an implication `φ → ψ` to `¬φ ∨ ψ`, and a universal quantifier to a conjunction over
the `n` elements. The lemmas here give the semantics of these gadgets and the inductive steps of
the depth, size and leaf bounds, so that each compiler only handles its atomic formulas. -/

/-- A constant has depth one. -/
@[simp] theorem depth_constUnbounded (b : Bool) : (constUnbounded b : Formula _ N).depth = 1 := by
  cases b <;> rfl

/-- A constant is a single operation node. -/
@[simp] theorem size_constUnbounded (b : Bool) : (constUnbounded b : Formula _ N).size = 1 := by
  cases b <;> rfl

/-- A constant has no input leaves. -/
@[simp] theorem leafSize_constUnbounded (b : Bool) :
    (constUnbounded b : Formula _ N).leafSize = 0 := by
  cases b <;> rfl

/-- The compiled implication `¬A ∨ B` is true exactly when `A` implies `B`. -/
theorem eval_imp_iff (A B : Formula Unbounded.signature N) (y : Fin N → Bool) :
    (Formula.gate (σ := Unbounded.signature) (.or 2) ![.gate .not ![A], B]).eval
        Unbounded.interpretation y = true ↔
      (A.eval Unbounded.interpretation y = true → B.eval Unbounded.interpretation y = true) := by
  simp [Fin.exists_fin_two, imp_iff_not_or]

/-- The compiled quantifier, a conjunction of `n` formulas, is true exactly when each is. -/
theorem eval_all_iff (A : Fin n → Formula Unbounded.signature N) (y : Fin N → Bool) :
    (Formula.gate (σ := Unbounded.signature) (.and n) A).eval Unbounded.interpretation y =
        true ↔
      ∀ a, (A a).eval Unbounded.interpretation y = true := by
  simp only [Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_iff]

/-- The compiled implication is two levels deeper than its arguments. -/
theorem depth_imp_le {A B : Formula Unbounded.signature N} {a b : ℕ} (hA : A.depth ≤ a)
    (hB : B.depth ≤ b) :
    (Formula.gate (σ := Unbounded.signature) (.or 2) ![.gate .not ![A], B]).depth ≤
      max a b + 2 := by
  circuit_bound

/-- The compiled quantifier is one level deeper than its arguments. -/
theorem depth_all_le {A : Fin n → Formula Unbounded.signature N} {a : ℕ}
    (hA : ∀ i, (A i).depth ≤ a) :
    (Formula.gate (σ := Unbounded.signature) (.and n) A).depth ≤ a + 1 := by
  circuit_bound

/-- The inductive step of the polynomial size bound for the compiled implication. -/
theorem size_imp_le {A B : Formula Unbounded.signature N} {a b : ℕ}
    (hA : A.size ≤ a * (n + 2) ^ a) (hB : B.size ≤ b * (n + 2) ^ b) :
    (Formula.gate (σ := Unbounded.signature) (.or 2) ![.gate .not ![A], B]).size ≤
      (a + b + 1) * (n + 2) ^ (a + b + 1) := by
  have ha : (n + 2) ^ a ≤ (n + 2) ^ (a + b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : (n + 2) ^ b ≤ (n + 2) ^ (a + b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 2 ≤ (n + 2) ^ (a + b + 1) :=
    (show 2 ≤ n + 2 by omega).trans (Nat.le_self_pow (by omega) _)
  circuit_bound

/-- The inductive step of the polynomial size bound for the compiled quantifier. -/
theorem size_all_le {A : Fin n → Formula Unbounded.signature N} {a : ℕ} (ha : 0 < a)
    (hA : ∀ i, (A i).size ≤ a * (n + 2) ^ a) :
    (Formula.gate (σ := Unbounded.signature) (.and n) A).size ≤
      (a + 1) * (n + 2) ^ (a + 1) := by
  let _ := ha
  circuit_bound [pow_succ, Unbounded.Op.arity]

/-- The inductive step of the polynomial leaf bound for the compiled implication. -/
theorem leafSize_imp_le {A B : Formula Unbounded.signature N} {a b : ℕ}
    (hA : A.leafSize ≤ (n + 2) ^ a) (hB : B.leafSize ≤ (n + 2) ^ b) :
    (Formula.gate (σ := Unbounded.signature) (.or 2) ![.gate .not ![A], B]).leafSize ≤
      (n + 2) ^ (a + b + 1) := by
  have := Nat.pow_le_pow_right (n := n + 2) (by omega) (show a ≤ a + b by omega)
  have := Nat.pow_le_pow_right (n := n + 2) (by omega) (show b ≤ a + b by omega)
  circuit_bound [pow_succ]

/-- The inductive step of the polynomial leaf bound for the compiled quantifier. -/
theorem leafSize_all_le {A : Fin n → Formula Unbounded.signature N} {a : ℕ}
    (hA : ∀ i, (A i).leafSize ≤ (n + 2) ^ a) :
    (Formula.gate (σ := Unbounded.signature) (.and n) A).leafSize ≤ (n + 2) ^ (a + 1) := by
  circuit_bound [pow_succ, Unbounded.Op.arity]

/-- Compile a first-order formula with bound-variable assignment `xs` over the unbounded fan-in
basis. The wiring `spec` maps each relation atom to an input or a constant; equality compares
the values of the variables (`Cslib.Logic.FO.termVar`). An implication becomes a disjunction
with one negated argument, and a universal quantifier a conjunction over the `n` elements. -/
def toUnbounded (spec : Atom L n → Fin N ⊕ Bool) :
    ∀ {k}, L.BoundedFormula Empty k → (Fin k → Fin n) → Formula Unbounded.signature N
  | _, .falsum, _ => constUnbounded false
  | _, .equal t₁ t₂, xs =>
    constUnbounded (decide (Sum.elim Empty.elim xs (termVar t₁) =
      Sum.elim Empty.elim xs (termVar t₂)))
  | _, .rel R ts, xs =>
    match spec ⟨⟨_, R⟩, fun i => Sum.elim Empty.elim xs (termVar (ts i))⟩ with
    | .inl i => .input i
    | .inr b => constUnbounded b
  | _, .imp φ ψ, xs =>
    .gate (.or 2) ![.gate .not ![toUnbounded spec φ xs], toUnbounded spec ψ xs]
  | _, .all φ, xs => .gate (.and n) fun a => toUnbounded spec φ (Fin.snoc xs a)

/-- The compiled formula decides realization whenever the input and wiring agree with the
relations of the structure on `Fin n`. -/
theorem eval_toUnbounded [L.Structure (Fin n)] {spec : Atom L n → Fin N ⊕ Bool}
    {x : Fin N → Bool} (hspec : SpecMatches spec x) {k : ℕ}
    (φ : L.BoundedFormula Empty k) (xs : Fin k → Fin n) :
    (toUnbounded spec φ xs).eval Unbounded.interpretation x = true ↔
      φ.Realize Empty.elim xs := by
  induction φ with
  | falsum => simp [toUnbounded, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [toUnbounded, eval_constUnbounded, decide_eq_true_iff, BoundedFormula.Realize,
      realize_termVar]
  | rel R ts =>
    simp only [toUnbounded, BoundedFormula.Realize, realize_termVar]
    rw [hspec R]
    cases spec ⟨⟨_, R⟩, fun i => Sum.elim Empty.elim xs (termVar (ts i))⟩ <;> simp
  | imp φ ψ ihφ ihψ => simp only [toUnbounded, eval_imp_iff, ihφ, ihψ, BoundedFormula.Realize]
  | all φ ih =>
    simp only [toUnbounded, eval_all_iff, BoundedFormula.Realize]
    exact forall_congr' fun a => ih _

/-- For a sentence, agreement of the atomic facts suffices to decide satisfaction. -/
theorem eval_toUnbounded_sentence [L.Structure (Fin n)] {spec : Atom L n → Fin N ⊕ Bool}
    {x : Fin N → Bool} (hspec : SpecMatches spec x) (φ : L.Sentence) :
    (toUnbounded spec φ Fin.elim0).eval Unbounded.interpretation x = true ↔ Fin n ⊨ φ := by
  rw [eval_toUnbounded hspec, Sentence.Realize, Formula.Realize,
    Subsingleton.elim (Empty.elim : Empty → Fin n) default,
    Subsingleton.elim (Fin.elim0 : Fin 0 → Fin n) default]

/-- A measure of the depth of a first-order formula: atomic formulas count one, an implication two
more than its arguments, and a quantifier one more than its body. -/
def foDepth : ∀ {k}, L.BoundedFormula Empty k → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ ψ => max (foDepth φ) (foDepth ψ) + 2
  | _, .all φ => foDepth φ + 1

/-- The number of nodes of a first-order formula. -/
def foSize : ∀ {k}, L.BoundedFormula Empty k → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ ψ => foSize φ + foSize ψ + 1
  | _, .all φ => foSize φ + 1

omit [L.IsRelational] in
/-- Every first-order formula has positive node count. -/
theorem foSize_pos {k : ℕ} (φ : L.BoundedFormula Empty k) : 0 < foSize φ := by
  cases φ <;> simp [foSize]

/-- **The depth does not depend on the universe.** -/
theorem depth_toUnbounded_le (spec : Atom L n → Fin N ⊕ Bool) {k : ℕ}
    (φ : L.BoundedFormula Empty k) (xs : Fin k → Fin n) :
    (toUnbounded spec φ xs).depth ≤ foDepth φ := by
  induction φ with
  | falsum | equal => simp [toUnbounded, foDepth]
  | rel =>
    simp only [toUnbounded, foDepth]
    split <;> simp
  | imp φ ψ ihφ ihψ => exact depth_imp_le (ihφ xs) (ihψ xs)
  | all φ ih => exact depth_all_le fun a => ih _

/-- **The size is polynomial in the universe.** -/
theorem size_toUnbounded_le (spec : Atom L n → Fin N ⊕ Bool) {k : ℕ}
    (φ : L.BoundedFormula Empty k) (xs : Fin k → Fin n) :
    (toUnbounded spec φ xs).size ≤ foSize φ * (n + 2) ^ foSize φ := by
  induction φ with
  | falsum | equal => simp [toUnbounded, foSize]
  | rel =>
    simp only [toUnbounded, foSize]
    split <;> simp
  | imp φ ψ ihφ ihψ => exact size_imp_le (ihφ xs) (ihψ xs)
  | all φ ih => exact size_all_le (foSize_pos φ) fun a => ih _

/-- **The number of leaves is polynomial in the universe.** -/
theorem leafSize_toUnbounded_le (spec : Atom L n → Fin N ⊕ Bool) {k : ℕ}
    (φ : L.BoundedFormula Empty k) (xs : Fin k → Fin n) :
    (toUnbounded spec φ xs).leafSize ≤ (n + 2) ^ foSize φ := by
  induction φ with
  | falsum | equal => simp [toUnbounded, foSize]
  | rel =>
    simp only [toUnbounded, foSize]
    split <;> simp
  | imp φ ψ ihφ ihψ => exact leafSize_imp_le (ihφ xs) (ihψ xs)
  | all φ ih => exact leafSize_all_le fun a => ih _

/-! ### Arbitrary finite structures -/

private theorem eval_toUnbounded_model (e : Atom L n ≃ Fin N) (x : Atom L n → Bool)
    (φ : L.Sentence) :
    (toUnbounded (relationalSpec e) φ Fin.elim0).eval Unbounded.interpretation (x ∘ e.symm) =
      true ↔ Model x ⊨ φ :=
  @eval_toUnbounded_sentence L _ n N (atomStructure x) (relationalSpec e) (x ∘ e.symm)
    (specMatches_relationalSpec_model e x) φ

section Structures

variable {M : Type*} [L.Structure M]

/-- The translation of a sentence decides it on every structure, through its atomic facts. -/
theorem eval_toUnbounded_atomsOf (e : Atom L n ≃ Fin N) (eM : M ≃ Fin n) (φ : L.Sentence) :
    (toUnbounded (relationalSpec e) φ Fin.elim0).eval Unbounded.interpretation
      (atomsOf (L := L) eM ∘ e.symm) = true ↔ M ⊨ φ :=
  (eval_toUnbounded_model e (atomsOf (L := L) eM) φ).trans (realize_iff_atomsOf eM φ).symm

end Structures

/-- **First-order sentences are decided in constant depth**: for a relational language, every
sentence is decided on the structures with `n` elements, given by their atomic facts, by a formula
of negations and unbounded fan-in conjunctions and disjunctions whose depth does not depend on `n`
and whose size is polynomial in `n`. -/
theorem exists_formula_realize (φ : L.Sentence) (e : Atom L n ≃ Fin N) :
    ∃ F : Formula Unbounded.signature N,
      (∀ x : Atom L n → Bool, F.eval Unbounded.interpretation (x ∘ e.symm) = true ↔
        Model x ⊨ φ) ∧
      F.depth ≤ foDepth φ ∧ F.size ≤ foSize φ * (n + 2) ^ foSize φ :=
  ⟨toUnbounded (relationalSpec e) φ Fin.elim0, fun x => eval_toUnbounded_model e x φ,
    depth_toUnbounded_le _ φ _, size_toUnbounded_le _ φ _⟩

/-- The same formula decides the sentence on every structure with `n` elements, through any
enumeration of it. -/
theorem exists_formula_realize_structure (φ : L.Sentence) (e : Atom L n ≃ Fin N) :
    ∃ F : Formula Unbounded.signature N,
      (∀ (M : Type) [L.Structure M] (eM : M ≃ Fin n),
        F.eval Unbounded.interpretation (atomsOf (L := L) eM ∘ e.symm) = true ↔ M ⊨ φ) ∧
      F.depth ≤ foDepth φ ∧ F.size ≤ foSize φ * (n + 2) ^ foSize φ := by
  obtain ⟨F, hF, hd, hs⟩ := exists_formula_realize φ e
  exact ⟨F, fun M _ eM => (hF _).trans (realize_iff_atomsOf eM φ).symm, hd, hs⟩

end Cslib.Circuits.Boolean.ModelChecking
