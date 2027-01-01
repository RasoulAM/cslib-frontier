/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.QuantifierFree
import CslibFrontier.Tactic.FirstOrder.Simp
import CslibFrontier.Tactic.LRATTauto

/-!
# First-order projection formulas

A projection chooses a constant or one signed input-relation bit using only numeric information.
`ProjectionFormula N L α` separates the numeric language `N` from the input language `L`.
Its internal nodes test formulas of `N`; its leaves are constants or input literals. Consequently
neither the choice of input bit nor its polarity can depend on input-relation values.

The syntax is a decision-tree presentation of the mutually exclusive numeric cases in the
definition of first-order projections [Immerman and Landau, Definition 3.6][ImmermanLandau1995].
Numeric guards may contain quantifiers;
quantifier-free interpretations with arbitrary Boolean combinations of input relations are not
projections. The numeric vocabulary is a parameter: no interpretation of order or BIT, or
machine resource bound, is implicit in this definition.

## Main definitions

* `Cslib.Logic.FO.LiteralArg`, `Cslib.Logic.FO.LiteralArg.eval`,
  `Cslib.Logic.FO.LiteralArg.toTerm`: a literal argument, either a free variable or a constant of
  the numeric vocabulary `N`, its evaluation, and its term view.
* `Cslib.Logic.FO.InputLiteral`, `Cslib.Logic.FO.InputLiteral.Realize`,
  `Cslib.Logic.FO.InputLiteral.not`, `Cslib.Logic.FO.InputLiteral.relabel`,
  `Cslib.Logic.FO.InputLiteral.substVar`, `Cslib.Logic.FO.InputLiteral.mapConst`,
  `Cslib.Logic.FO.InputLiteral.toFormula`: a constant or a signed relation applied to free
  variables and numeric constants, its semantics, negation, variable renaming, variable-to-argument
  substitution, numeric-constant translation, and formula view.
* `Cslib.Logic.FO.ProjectionFormula`, `Cslib.Logic.FO.ProjectionFormula.not`,
  `Cslib.Logic.FO.ProjectionFormula.relabel`, `Cslib.Logic.FO.ProjectionFormula.substVar`,
  `Cslib.Logic.FO.ProjectionFormula.subst`, `Cslib.Logic.FO.ProjectionFormula.IsQF`: numeric tests
  with input literals at the leaves, negation, variable renaming, argument substitution,
  guard/literal substitution, and quantifier-freeness.
* `Cslib.Logic.FO.ProjectionFormula.toFormula`: the ordinary formula over the sum of the two
  languages.
* `Cslib.Logic.FO.ProjectionFormula.select`: the literal selected by the numeric structure alone.
* `Cslib.Logic.FO.ProjectionFormula.Case`, `Cslib.Logic.FO.ProjectionFormula.caseGuard`,
  `Cslib.Logic.FO.ProjectionFormula.caseLiteral`: the leaf cases of a projection formula, their
  guard formulas, and their output literals.

## Main results

* `Cslib.Logic.FO.ProjectionFormula.realize_toFormula`: realization is that of the selected literal.
* `Cslib.Logic.FO.ProjectionFormula.exists_literal`: one selected literal works for all input
  structures.
* `Cslib.Logic.FO.ProjectionFormula.existsUnique_case`: the numeric cases partition assignments.
* `Cslib.Logic.FO.ProjectionFormula.realize_iff_exists_case`: disjoint-case normal form.
* `Cslib.Logic.FO.ProjectionFormula.realize_subst`,
  `Cslib.Logic.FO.ProjectionFormula.realize_subst_of_isQF`,
  `Cslib.Logic.FO.ProjectionFormula.realize_substVar`: truth-preserving substitution.
* `Cslib.Logic.FO.ProjectionFormula.realize_relabel`: variable renaming preserves realization.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999]
* [N. Immerman and S. Landau, *The Complexity of Iterated Multiplication*][ImmermanLandau1995]
-/

@[expose] public section

universe u v u' v' u'' v'' w

namespace Cslib.Logic.FO

open FirstOrder Language Structure

/-- An argument of an input-relation literal: either a free variable or a nullary constant symbol
of the numeric vocabulary `N`. Neither depends on input relations. -/
inductive LiteralArg (N : Language.{u, v}) (α : Type*) where
  /-- A free variable. -/
  | var (a : α)
  /-- A constant symbol of the numeric vocabulary `N`. -/
  | const (c : N.Constants)

namespace LiteralArg

variable {N : Language.{u, v}} {α β M : Type*}

/-- Coerce a free variable directly into a literal argument. -/
instance : Coe α (LiteralArg N α) :=
  ⟨LiteralArg.var⟩

/-- Evaluate a literal argument in a numeric structure under a variable assignment. -/
def eval [N.Structure M] (x : α → M) : LiteralArg N α → M
  | .var a => x a
  | .const c => constantMap c

/-- A variable literal argument evaluates to its assigned value. -/
@[simp, fo_realize]
theorem eval_var [N.Structure M] (x : α → M) (a : α) :
    (var a : LiteralArg N α).eval x = x a :=
  rfl

/-- A numeric-constant literal argument evaluates to its interpretation in `N`. -/
@[simp, fo_realize]
theorem eval_const [N.Structure M] (x : α → M) (c : N.Constants) :
    (const c : LiteralArg N α).eval x = constantMap c :=
  rfl

/-- View a literal argument as a term of the numeric vocabulary `N`. -/
def toTerm : LiteralArg N α → N.Term α
  | .var a => .var a
  | .const c => c.term

/-- The term `a.toTerm` evaluates to `a.eval x`. -/
@[simp, fo_realize]
theorem realize_toTerm [N.Structure M] (a : LiteralArg N α) (x : α → M) :
    a.toTerm.realize x = a.eval x := by
  cases a with
  | var => rfl
  | const c => exact Term.realize_constants

/-- Rename the variable in a literal argument, leaving numeric constants unchanged. -/
def map (f : α → β) : LiteralArg N α → LiteralArg N β
  | .var a => .var (f a)
  | .const c => .const c

/-- Substitute a literal argument for a variable, leaving numeric constants unchanged. -/
def bind (f : α → LiteralArg N β) : LiteralArg N α → LiteralArg N β
  | .var a => f a
  | .const c => .const c

/-- Translate numeric constant symbols in a literal argument, leaving variables unchanged. -/
def mapConst {N' : Language.{u'', v''}} (g : N.Constants → N'.Constants) :
    LiteralArg N α → LiteralArg N' α
  | .var a => .var a
  | .const c => .const (g c)

end LiteralArg

/-- A projection output is a constant or a single input-relation literal. Arguments are free
variables or constants of the numeric vocabulary `N`, so the address of the input bit is
independent of input relations. -/
inductive InputLiteral (N : Language.{u, v}) (L : Language.{u', v'}) (α : Type*) where
  /-- A constant truth value. -/
  | const (value : Bool)
  /-- A relation on variables and numeric constants, negated exactly when `negative` is true. -/
  | rel {n : ℕ} (symbol : L.Relations n) (args : Fin n → LiteralArg N α) (negative : Bool)

namespace InputLiteral

variable {N : Language.{u, v}} {L : Language.{u', v'}} {α β M : Type*}
  [N.Structure M] [L.Structure M]

/-- The truth value of a constant or input literal. -/
def Realize : InputLiteral N L α → (α → M) → Prop
  | .const b, _ => b = true
  | .rel R args neg, x =>
    if neg then ¬ RelMap R (fun i => (args i).eval x) else RelMap R (fun i => (args i).eval x)

/-- A constant input literal `.const b` holds if and only if `b = true`. -/
@[fo_realize]
theorem realize_const (b : Bool) (x : α → M) :
    (const b : InputLiteral N L α).Realize x ↔ b = true :=
  Iff.rfl

/-- A positive relation literal `.rel R args false` holds when `R` holds on the evaluated
arguments. -/
@[fo_realize]
theorem realize_rel_false {n : ℕ} (R : L.Relations n) (args : Fin n → LiteralArg N α)
    (x : α → M) :
    (rel R args false).Realize x ↔ RelMap R fun i => (args i).eval x :=
  Iff.rfl

/-- A negated relation literal `.rel R args true` holds when `R` does not hold on the evaluated
arguments. -/
@[fo_realize]
theorem realize_rel_true {n : ℕ} (R : L.Relations n) (args : Fin n → LiteralArg N α)
    (x : α → M) :
    (rel R args true).Realize x ↔ ¬ RelMap R fun i => (args i).eval x :=
  Iff.rfl

/-- Negate a literal, keeping its input address unchanged. -/
def not : InputLiteral N L α → InputLiteral N L α
  | .const b => .const (!b)
  | .rel R args neg => .rel R args (!neg)

/-- The negated literal `l.not` holds if and only if `l` does not hold. -/
@[simp, fo_realize]
theorem realize_not (l : InputLiteral N L α) (x : α → M) :
    l.not.Realize x ↔ ¬ l.Realize x := by
  cases l with
  | const b => cases b <;> simp [not, Realize]
  | rel R args neg => cases neg <;> simp [not, Realize]

/-- Rename the variables of an input literal, leaving numeric constants unchanged. -/
def relabel (f : α → β) : InputLiteral N L α → InputLiteral N L β
  | .const b => .const b
  | .rel R args neg => .rel R (fun i => (args i).map f) neg

/-- Relabeling a literal by `f` evaluates it under the assignment `x ∘ f`. -/
@[simp, fo_realize]
theorem realize_relabel (f : α → β) (l : InputLiteral N L α) (x : β → M) :
    (l.relabel f).Realize x ↔ l.Realize (x ∘ f) := by
  cases l with
  | const b => rfl
  | rel R args neg =>
    have hargs : (fun i => ((args i).map f).eval x) = fun i => (args i).eval (x ∘ f) := by
      funext i
      cases args i <;> rfl
    simp only [relabel, Realize, hargs]

/-- Substitute literal arguments (variables or numeric constants) for the variables of an input
literal. -/
def substVar (f : α → LiteralArg N β) : InputLiteral N L α → InputLiteral N L β
  | .const b => .const b
  | .rel R args neg => .rel R (fun i => (args i).bind f) neg

/-- Substituting literal arguments evaluates a literal under `fun a => (f a).eval x`. -/
@[simp, fo_realize]
theorem realize_substVar (f : α → LiteralArg N β) (l : InputLiteral N L α) (x : β → M) :
    (l.substVar f).Realize x ↔ l.Realize (fun a => (f a).eval x) := by
  cases l with
  | const b => rfl
  | rel R args neg =>
    have hargs : (fun i => ((args i).bind f).eval x) =
        fun i => (args i).eval (fun a => (f a).eval x) := by
      funext i
      cases args i <;> rfl
    simp only [substVar, Realize, hargs]

/-- Translate numeric constant symbols inside an input literal. -/
def mapConst {N' : Language.{u'', v''}} (g : N.Constants → N'.Constants) :
    InputLiteral N L α → InputLiteral N' L α
  | .const b => .const b
  | .rel R args neg => .rel R (fun i => (args i).mapConst g) neg

/-- Translating numeric constants by a map agreeing on `constantMap` preserves literal
realization. -/
theorem realize_mapConst {N' : Language.{u'', v''}} [N'.Structure M]
    (g : N.Constants → N'.Constants)
    (hg : ∀ c, constantMap (L := N') (M := M) (g c) = constantMap (L := N) (M := M) c)
    (l : InputLiteral N L α) (x : α → M) :
    (l.mapConst g).Realize x ↔ l.Realize x := by
  cases l with
  | const b => rfl
  | rel R args neg =>
    have hargs : (fun i => ((args i).mapConst g).eval x) = fun i => (args i).eval x := by
      funext i
      cases h : args i with
      | var => rfl
      | const c => exact hg c
    simp only [mapConst, Realize, hargs]

/-- View an input literal as a formula of the sum vocabulary `N.sum L`. -/
def toFormula : InputLiteral N L α → (N.sum L).Formula α
  | .const b => if b then ⊤ else ⊥
  | .rel R args neg =>
    let atom := (LHom.sumInr.onRelation R).formula fun i => LHom.sumInl.onTerm (args i).toTerm
    if neg then atom.not else atom

/-- The formula `l.toFormula` is realized if and only if `l` is realized. -/
@[simp, fo_realize]
theorem realize_toFormula (l : InputLiteral N L α) (x : α → M) :
    l.toFormula.Realize x ↔ l.Realize x := by
  cases l with
  | const b => cases b <;> simp [toFormula, Realize]
  | rel R args neg =>
    have hrel :
        ((LHom.sumInr.onRelation R).formula
            fun i => LHom.sumInl.onTerm (args i).toTerm).Realize x ↔
          RelMap R fun i => (args i).eval x := by
      rw [Formula.realize_rel]
      refine iff_of_eq (congrArg (RelMap R) (funext fun i => ?_))
      rw [LHom.realize_onTerm, LiteralArg.realize_toTerm]
    cases neg
    · exact hrel
    · exact Formula.realize_not.trans (not_congr hrel)

/-- Every input literal is quantifier-free. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem isQF_toFormula (l : InputLiteral N L α) : l.toFormula.IsQF := by
  rcases l with (_ | _) | ⟨R, args, _ | _⟩
  · exact BoundedFormula.isQF_bot
  · exact BoundedFormula.IsQF.top
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

end InputLiteral

/-- A first-order projection formula: numeric tests may choose between input literals, but
input values cannot occur in the tests. `N` and `L` are separate vocabularies. -/
inductive ProjectionFormula (N : Language.{u, v}) (L : Language.{u', v'}) (α : Type*) where
  /-- A constant or a single signed input bit (with variable or numeric-constant arguments). -/
  | leaf (literal : InputLiteral N L α)
  /-- Test a numeric formula, independently of the input relations. -/
  | branch (guard : N.Formula α) (yes no : ProjectionFormula N L α)

namespace ProjectionFormula

variable {N : Language.{u, v}} {L : Language.{u', v'}} {α β M : Type*}

/-- Translate numeric tests and input literals to the sum language. -/
def toFormula : ProjectionFormula N L α → (N.sum L).Formula α
  | .leaf l => l.toFormula
  | .branch guard yes no =>
    let φ := LHom.sumInl.onFormula guard
    (φ ⊓ yes.toFormula) ⊔ (φ.not ⊓ no.toFormula)

open Classical in
/-- Choose the output literal using only the numeric structure and the variable assignment.
There is deliberately no `L.Structure M` parameter. -/
noncomputable def select [N.Structure M] (x : α → M) :
    ProjectionFormula N L α → InputLiteral N L α
  | .leaf l => l
  | .branch guard yes no => if guard.Realize x then yes.select x else no.select x

/-- The output of a projection is exactly one literal selected without inspecting the input
relations. This statement holds for every interpretation of the input vocabulary. -/
theorem realize_toFormula [N.Structure M] [L.Structure M] (p : ProjectionFormula N L α)
    (x : α → M) : p.toFormula.Realize x ↔ (p.select x).Realize x := by
  induction p with
  | leaf l => simp [toFormula, select]
  | branch guard yes no ihy ihn =>
    fo_simp [toFormula, ihy, ihn, select]
    split_ifs <;> lrat_tauto

/-- A leaf is realized as its literal. -/
@[fo_realize]
theorem realize_toFormula_leaf [N.Structure M] [L.Structure M] (l : InputLiteral N L α)
    (x : α → M) : (leaf l : ProjectionFormula N L α).toFormula.Realize x ↔ l.Realize x := by
  simp [toFormula]

/-- A branch is realized as its first or second subtree, as its numeric guard holds or not. -/
@[fo_realize]
theorem realize_toFormula_branch [N.Structure M] [L.Structure M] (guard : N.Formula α)
    (yes no : ProjectionFormula N L α) (x : α → M) :
    (branch guard yes no).toFormula.Realize x ↔
      guard.Realize x ∧ yes.toFormula.Realize x ∨ ¬ guard.Realize x ∧ no.toFormula.Realize x := by
  fo_simp [toFormula]

/-- A single literal works for every interpretation of the input relations. The existential
choice precedes the input structure: the selected literal cannot depend on input bits. -/
theorem exists_literal [N.Structure M] (p : ProjectionFormula N L α) (x : α → M) :
    ∃ l : InputLiteral N L α, ∀ (_ : L.Structure M),
      p.toFormula.Realize x ↔ l.Realize x :=
  ⟨p.select x, fun _ => p.realize_toFormula x⟩

/-- Negate the output, leaving all numeric tests unchanged. -/
def not : ProjectionFormula N L α → ProjectionFormula N L α
  | .leaf l => .leaf l.not
  | .branch guard yes no => .branch guard yes.not no.not

/-- Selecting a literal from `p.not` negates the literal selected from `p`. -/
@[simp]
theorem select_not [N.Structure M] (p : ProjectionFormula N L α) (x : α → M) :
    p.not.select x = (p.select x).not := by
  induction p with
  | leaf => rfl
  | branch guard yes no ihy ihn => simp only [not, select, ihy, ihn]; split_ifs <;> rfl

/-- Rename every free variable in numeric tests and input literals. -/
def relabel (f : α → β) : ProjectionFormula N L α → ProjectionFormula N L β
  | .leaf l => .leaf (l.relabel f)
  | .branch guard yes no => .branch (guard.relabel f) (yes.relabel f) (no.relabel f)

/-- Selecting a literal from `p.relabel f` relabels the literal selected under `x ∘ f`. -/
@[simp]
theorem select_relabel [N.Structure M] (f : α → β) (p : ProjectionFormula N L α) (x : β → M) :
    (p.relabel f).select x = (p.select (x ∘ f)).relabel f := by
  classical
  induction p with
  | leaf => rfl
  | branch guard yes no ihy ihn =>
    simp only [relabel, select, Formula.realize_relabel, ihy, ihn]
    split_ifs <;> rfl

/-- Relabeling a projection formula by `f` evaluates its formula under `x ∘ f`. -/
@[fo_realize]
theorem realize_relabel [N.Structure M] [L.Structure M]
    (f : α → β) (p : ProjectionFormula N L α) (x : β → M) :
    (p.relabel f).toFormula.Realize x ↔ p.toFormula.Realize (x ∘ f) := by
  simp only [realize_toFormula, select_relabel, InputLiteral.realize_relabel]

/-- Substitute literal arguments (variables or numeric constants) for free variables in both
numeric guards and leaf literals. -/
def substVar (f : α → LiteralArg N β) : ProjectionFormula N L α → ProjectionFormula N L β
  | .leaf l => .leaf (l.substVar f)
  | .branch guard yes no =>
    .branch (guard.subst fun a => (f a).toTerm) (yes.substVar f) (no.substVar f)

/-- Selecting a literal from `p.substVar f` substitutes `f` into the literal selected under
`fun a => (f a).eval x`. -/
@[simp]
theorem select_substVar [N.Structure M] (f : α → LiteralArg N β) (p : ProjectionFormula N L α)
    (x : β → M) :
    (p.substVar f).select x = (p.select (fun a => (f a).eval x)).substVar f := by
  classical
  induction p with
  | leaf => rfl
  | branch guard yes no ihy ihn =>
    have hguard : Formula.Realize (guard.subst fun a => (f a).toTerm) x ↔
        guard.Realize (fun a => (f a).eval x) := by
      simp only [Formula.Realize, BoundedFormula.realize_subst, LiteralArg.realize_toTerm]
    simp only [substVar, select, hguard, ihy, ihn]
    split_ifs <;> rfl

/-- Substituting literal arguments by `f` evaluates a projection formula under
`fun a => (f a).eval x`. -/
@[fo_realize]
theorem realize_substVar [N.Structure M] [L.Structure M]
    (f : α → LiteralArg N β) (p : ProjectionFormula N L α) (x : β → M) :
    (p.substVar f).toFormula.Realize x ↔ p.toFormula.Realize (fun a => (f a).eval x) := by
  simp only [realize_toFormula, select_substVar, InputLiteral.realize_substVar]

/-- The formula of `p.not` holds if and only if the formula of `p` does not hold. -/
@[simp, fo_realize]
theorem realize_not [N.Structure M] [L.Structure M] (p : ProjectionFormula N L α)
    (x : α → M) : p.not.toFormula.Realize x ↔ ¬ p.toFormula.Realize x := by
  simp only [realize_toFormula, select_not, InputLiteral.realize_not]

/-- Substitute numeric tests and input literals independently. In particular, replacing each
input literal by a projection preserves the one-input-bit restriction. -/
def subst {N' L' : Language} (guard : N.Formula α → N'.Formula β)
    (literal : InputLiteral N L α → ProjectionFormula N' L' β) :
    ProjectionFormula N L α → ProjectionFormula N' L' β
  | .leaf l => literal l
  | .branch g yes no => .branch (guard g) (yes.subst guard literal) (no.subst guard literal)

/-- Correct substitutions of numeric tests and input literals preserve truth. The source and
target structures need not have the same universe or vocabulary. -/
theorem realize_subst {N' L' : Language} {M' : Type*}
    [N.Structure M] [L.Structure M] [N'.Structure M'] [L'.Structure M']
    (guard : N.Formula α → N'.Formula β)
    (literal : InputLiteral N L α → ProjectionFormula N' L' β)
    (x : α → M) (y : β → M')
    (hguard : ∀ g, (guard g).Realize y ↔ g.Realize x)
    (hliteral : ∀ l, (literal l).toFormula.Realize y ↔ l.Realize x)
    (p : ProjectionFormula N L α) :
    (p.subst guard literal).toFormula.Realize y ↔ p.toFormula.Realize x := by
  induction p with
  | leaf l => simpa [subst, toFormula] using hliteral l
  | branch g yes no ihy ihn =>
    fo_simp [subst, toFormula, hguard, ihy, ihn]

/-- All numeric tests are quantifier-free. The vocabulary is still a parameter; this property
alone does not select the classical numeric vocabulary or exclude BIT. -/
def IsQF : ProjectionFormula N L α → Prop
  | .leaf _ => True
  | .branch guard yes no => guard.IsQF ∧ yes.IsQF ∧ no.IsQF

/-- Every leaf projection formula is quantifier-free. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem isQF_leaf (l : InputLiteral N L α) : (leaf l : ProjectionFormula N L α).IsQF :=
  trivial

/-- A branch of quantifier-free subformulas with a quantifier-free guard is quantifier-free. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem IsQF.branch {guard : N.Formula α} {yes no : ProjectionFormula N L α} (hguard : guard.IsQF)
    (hyes : yes.IsQF) (hno : no.IsQF) : (branch guard yes no).IsQF :=
  ⟨hguard, hyes, hno⟩

/-- Quantifier-free numeric tests give a quantifier-free ordinary formula. Quantifier-freeness
of an arbitrary ordinary formula does not ensure it is a projection: it can mix input bits. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem IsQF.toFormula {p : ProjectionFormula N L α} (h : p.IsQF) : p.toFormula.IsQF := by
  induction p with
  | leaf l => exact l.isQF_toFormula
  | branch guard yes no ihy ihn =>
    have hg := ForMathlib.FirstOrder.Language.BoundedFormula.IsQF.onBoundedFormula h.1
      (LHom.sumInl (L' := L))
    exact (hg.inf (ihy h.2.1)).sup (hg.not.inf (ihn h.2.2))

/-- Negating a quantifier-free projection formula preserves quantifier-freeness. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem IsQF.not {p : ProjectionFormula N L α} (h : p.IsQF) : p.not.IsQF := by
  induction p with
  | leaf => trivial
  | branch _ _ _ ihy ihn => exact ⟨h.1, ihy h.2.1, ihn h.2.2⟩

/-- Relabeling a quantifier-free projection formula preserves quantifier-freeness. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem IsQF.relabel {p : ProjectionFormula N L α} (h : p.IsQF) (f : α → β) :
    (p.relabel f).IsQF := by
  induction p with
  | leaf => trivial
  | branch _ _ _ ihy ihn => exact ⟨h.1.relabel _, ihy h.2.1, ihn h.2.2⟩

/-- Substituting literal arguments into a quantifier-free projection formula preserves
quantifier-freeness. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem IsQF.substVar {p : ProjectionFormula N L α} (h : p.IsQF) (f : α → LiteralArg N β) :
    (p.substVar f).IsQF := by
  have hsubst : ∀ {n : ℕ} {φ : N.BoundedFormula α n},
      φ.IsQF → (φ.subst fun a => (f a).toTerm).IsQF := by
    intro n φ hφ
    induction hφ with
    | falsum => exact .falsum
    | of_isAtomic ha =>
      cases ha with
      | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
    | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  induction p with
  | leaf => trivial
  | branch _ _ _ ihy ihn => exact ⟨hsubst h.1, ihy h.2.1, ihn h.2.2⟩

/-- A conditional between quantifier-free projection formulas is quantifier-free. -/
@[aesop safe apply (rule_sets := [FirstOrder])]
theorem IsQF.ite {P : Prop} [Decidable P] {p q : ProjectionFormula N L α}
    (hp : p.IsQF) (hq : q.IsQF) : (if P then p else q).IsQF := by
  split_ifs <;> assumption

/-- Substituting quantifier-free guards and quantifier-free projections into a quantifier-free
projection formula preserves quantifier-freeness. -/
theorem IsQF.subst {N' L' : Language} {p : ProjectionFormula N L α} (h : p.IsQF)
    (guard : N.Formula α → N'.Formula β)
    (literal : InputLiteral N L α → ProjectionFormula N' L' β)
    (hguard : ∀ g, g.IsQF → (guard g).IsQF) (hliteral : ∀ l, (literal l).IsQF) :
    (p.subst guard literal).IsQF := by
  induction p with
  | leaf l => exact hliteral l
  | branch g _ _ ihy ihn => exact ⟨hguard g h.1, ihy h.2.1, ihn h.2.2⟩

/-- Correct substitutions of quantifier-free numeric tests and input literals preserve truth on
quantifier-free projection formulas. -/
theorem realize_subst_of_isQF {N' L' : Language} {M' : Type*}
    [N.Structure M] [L.Structure M] [N'.Structure M'] [L'.Structure M']
    {p : ProjectionFormula N L α} (hp : p.IsQF)
    (guard : N.Formula α → N'.Formula β)
    (literal : InputLiteral N L α → ProjectionFormula N' L' β)
    (x : α → M) (y : β → M')
    (hguard : ∀ g, g.IsQF → ((guard g).Realize y ↔ g.Realize x))
    (hliteral : ∀ l, (literal l).toFormula.Realize y ↔ l.Realize x) :
    (p.subst guard literal).toFormula.Realize y ↔ p.toFormula.Realize x := by
  induction p with
  | leaf l => simpa [subst, toFormula] using hliteral l
  | branch g yes no ihy ihn =>
    rcases hp with ⟨hg, hyes, hno⟩
    fo_simp [subst, toFormula, hguard g hg, ihy hyes, ihn hno]

/-- The finitely many leaf occurrences of a projection formula. Distinct occurrences remain
distinct even when they carry the same literal. -/
def Case : ProjectionFormula N L α → Type
  | .leaf _ => Unit
  | .branch _ yes no => yes.Case ⊕ no.Case

/-- A projection formula has finitely many leaf cases. -/
noncomputable instance (p : ProjectionFormula N L α) : Fintype p.Case := by
  induction p with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | branch _ _ _ ihy ihn => exact inferInstanceAs (Fintype (_ ⊕ _))

/-- The conjunction of numeric tests on the path to a leaf. -/
def caseGuard : (p : ProjectionFormula N L α) → p.Case → N.Formula α
  | .leaf _, _ => ⊤
  | .branch guard yes _, .inl c => guard ⊓ yes.caseGuard c
  | .branch guard _ no, .inr c => guard.not ⊓ no.caseGuard c

/-- The literal at a leaf occurrence. -/
def caseLiteral : (p : ProjectionFormula N L α) → p.Case → InputLiteral N L α
  | .leaf l, _ => l
  | .branch _ yes _, .inl c => yes.caseLiteral c
  | .branch _ _ no, .inr c => no.caseLiteral c

/-- The numeric cases form a partition, including on empty structures whenever an assignment
of the free variables exists. -/
theorem existsUnique_case [N.Structure M] (p : ProjectionFormula N L α) (x : α → M) :
    ∃! c : p.Case, (p.caseGuard c).Realize x := by
  induction p with
  | leaf l => exact ⟨(), by simp [caseGuard], fun c _ => Unit.ext c ()⟩
  | branch guard yes no ihy ihn =>
    classical
    by_cases h : guard.Realize x
    · obtain ⟨c, hc, unique⟩ := ihy
      refine ⟨Sum.inl c, by simpa [caseGuard, h] using hc, ?_⟩
      rintro (d | d) hd
      · exact congrArg Sum.inl (unique d (by simpa [caseGuard, h] using hd))
      · simp [caseGuard, h] at hd
    · obtain ⟨c, hc, unique⟩ := ihn
      refine ⟨Sum.inr c, by simpa [caseGuard, h] using hc, ?_⟩
      rintro (d | d) hd
      · simp [caseGuard, h] at hd
      · exact congrArg Sum.inr (unique d (by simpa [caseGuard, h] using hd))

/-- A projection is the disjunction of its mutually exclusive numeric cases, each conjoined
with one constant or signed input literal. -/
theorem realize_iff_exists_case [N.Structure M] [L.Structure M]
    (p : ProjectionFormula N L α) (x : α → M) :
    p.toFormula.Realize x ↔
      ∃ c : p.Case, (p.caseGuard c).Realize x ∧ (p.caseLiteral c).Realize x := by
  induction p with
  | leaf l => simp [Case, toFormula, caseGuard, caseLiteral]
  | branch guard yes no ihy ihn =>
    fo_simp [toFormula, ihy, ihn, Case, Sum.exists, caseGuard, caseLiteral]
    aesop

end ProjectionFormula

end Cslib.Logic.FO
