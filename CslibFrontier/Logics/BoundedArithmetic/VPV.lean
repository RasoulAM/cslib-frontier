/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.ScopedVar
public import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Find

/-!
# The Two-Sorted Bounded Arithmetic Theory `VPV`

This module formalizes the syntax, semantics, and universal axiomatization of Cook and Nguyen's
two-sorted bounded arithmetic theory `VPV` for polynomial-time reasoning ([CookNguyen2010],
Chapters 5 and 8; following the universal presentation in §5.6 eqs. (5.37)–(5.41) and §8.1
Definitions 8.1–8.2 of the authors' draft):

* Typed de Bruijn syntax for base number terms `ℒ_A^2` (`0, 1, +, ·, |X|`), the polynomial-time
  vocabulary `ℒ_FP` (extending `ℒ_A^2` with predecessor `pd`, the string-extensionality witness
  `fSE`, open-formula string comprehension `F_{φ,t}` and bounded number minimization `f_{φ,t}` with
  `ℒ_A^2` bounds, and Cobham limited recursion `F_{G,H,t}` with `ℒ_A^2` length bounds), open
  `ℒ_FP`-formulas, and bounded-quantifier formulas `Σ₀ᴮ(ℒ_FP)`. (The published 2010 monograph,
  Chapter VIII, §VIII.2, equivalently omits fresh `f_{φ,t}` symbols above the `ℒ_{FAC⁰}` layer while
  retaining `F_{φ,t}` for all open `ℒ_FP`-formulas; both presentations yield the same open
  quantifier elimination and `Σ₀ᴮ(ℒ_FP)` comprehension, induction, and minimization schemes.)
* Two-sorted models `VPVModel` axiomatized strictly by the universal theory: `B1`–`B11`, `L1`, `L2`
  from `2-BASIC`, the predecessor axioms `B12'` and `B12''`, the `fSE` defining axiom and `SE'`,
  the bit-defining axiom of `F_{φ,t}`, the defining axiom of `f_{φ,t}`, and the base and truncated
  step axioms of `F_{G,H,t}`.
* Semantic derivation in every `VPVModel` of `B12`, `SE`, open induction, order transitivity,
  full bit-extensionality, explicit `ℒ_A^2` polynomial bounds for all `ℒ_FP` terms, quantifier
  elimination from `Σ₀ᴮ(ℒ_FP)` to open `ℒ_FP`-formulas (Lemma 8.3), and the `Σ₀ᴮ(ℒ_FP)-COMP`,
  `Σ₀ᴮ(ℒ_FP)-IND`, and `Σ₀ᴮ(ℒ_FP)-MIN` schemes (Lemma 8.7).
* The standard model `standardVPVModel` on `(ℕ, ℕ)` (representing finite binary strings via
  `Nat.testBit` and `Nat.size`), witnessing consistency of `VPVModel`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.Sort2`, `Env`: the two sorts (numbers and finite binary strings)
  and two-sorted environments (over `Cslib.Logic.ScopedVar` and `Cslib.Logic.ScopedEnv`).
* `Cslib.Logic.BoundedArithmetic.L2NumTerm`: base `ℒ_A^2` number terms (`0, 1, +, ·, |X|`).
* `Cslib.Logic.BoundedArithmetic.LFPNumTerm`, `LFPStrTerm`, `OpenFormula`, `TermEnv`: mutually
  inductive syntax of `ℒ_FP` terms and quantifier-free `ℒ_FP`-formulas.
* `Cslib.Logic.BoundedArithmetic.Sigma0BFormula`, `Sigma0BFormula.toOpen`: `Σ₀ᴮ(ℒ_FP)` formulas
  (no string quantifiers; number quantifiers bounded by `ℒ_FP` terms) and their translation to
  open `ℒ_FP`-formulas.
* `Cslib.Logic.BoundedArithmetic.VPVModel`: a two-sorted model of the universal theory `VPV`.
* `Cslib.Logic.BoundedArithmetic.standardVPVModel`: the standard model `(ℕ, ℕ)` of `VPV`.

## Main results

* `Cslib.Logic.BoundedArithmetic.VPVModel.b12`, `VPVModel.se`: the existential `2-BASIC` axioms
  `B12` and `SE` derived from `B12''`, the `fSE` axioms, and `SE'`.
* `Cslib.Logic.BoundedArithmetic.VPVModel.eval_le_bound`, `VPVModel.len_eval_le_lenBound`: every
  `ℒ_FP` number term (and the length of every `ℒ_FP` string term) is bounded by an `ℒ_A^2` term.
* `Cslib.Logic.BoundedArithmetic.VPVModel.realize_toOpen`: every `Σ₀ᴮ(ℒ_FP)` formula is equivalent
  in every `VPVModel` to its open `ℒ_FP`-formula translation `toOpen`.
* `Cslib.Logic.BoundedArithmetic.VPVModel.sigma0B_comp`, `VPVModel.sigma0B_ind`,
  `VPVModel.sigma0B_min`: the `Σ₀ᴮ(ℒ_FP)-COMP`, `Σ₀ᴮ(ℒ_FP)-IND`, and `Σ₀ᴮ(ℒ_FP)-MIN` schemes hold
  in every `VPVModel`.
* `Cslib.Logic.BoundedArithmetic.VPVModel.le_trans`, `VPVModel.str_ext`: transitivity of `≤` and
  full bit-extensionality in every `VPVModel`.

## References

* [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010]
-/

public section

namespace Cslib.Logic.BoundedArithmetic

/-! ### 1. Two-Sorted Syntax of `ℒ_A^2`, `ℒ_FP`, Open Formulas, and `Σ₀ᴮ(ℒ_FP)` -/

/-- The two sorts of two-sorted bounded arithmetic: unary numbers and finite binary strings. -/
inductive Sort2 : Type
  | num
  | str
  deriving DecidableEq, Repr

/-- Number terms in the base two-sorted vocabulary `ℒ_A^2` (`0, 1, +, ·, |X|`). Since `ℒ_A^2` has
no string function symbols, string-length terms `|X|` apply only to string variables; these terms
serve as explicit polynomial bounds in comprehension, minimization, and limited recursion. -/
inductive L2NumTerm : List Sort2 → Type
  | var {Γ : List Sort2} : ScopedVar Γ .num → L2NumTerm Γ
  | zero {Γ : List Sort2} : L2NumTerm Γ
  | one {Γ : List Sort2} : L2NumTerm Γ
  | add {Γ : List Sort2} : L2NumTerm Γ → L2NumTerm Γ → L2NumTerm Γ
  | mul {Γ : List Sort2} : L2NumTerm Γ → L2NumTerm Γ → L2NumTerm Γ
  | len {Γ : List Sort2} : ScopedVar Γ .str → L2NumTerm Γ

mutual

/-- Number-valued terms in the vocabulary `ℒ_FP` of `VPV`: `ℒ_A^2` extended with predecessor `pd`,
string-extensionality witness `fSE`, and bounded minimization `minNum t φ` (`f_{φ,t}`) for an
`ℒ_A^2` bound `t` and an open `ℒ_FP`-formula `φ`. -/
inductive LFPNumTerm : List Sort2 → Type
  | var {Γ : List Sort2} : ScopedVar Γ .num → LFPNumTerm Γ
  | zero {Γ : List Sort2} : LFPNumTerm Γ
  | one {Γ : List Sort2} : LFPNumTerm Γ
  | add {Γ : List Sort2} : LFPNumTerm Γ → LFPNumTerm Γ → LFPNumTerm Γ
  | mul {Γ : List Sort2} : LFPNumTerm Γ → LFPNumTerm Γ → LFPNumTerm Γ
  | pd {Γ : List Sort2} : LFPNumTerm Γ → LFPNumTerm Γ
  | len {Γ : List Sort2} : LFPStrTerm Γ → LFPNumTerm Γ
  | fSE {Γ : List Sort2} : LFPStrTerm Γ → LFPStrTerm Γ → LFPNumTerm Γ
  | minNum {Γ Δ : List Sort2} :
      L2NumTerm Δ → OpenFormula (.num :: Δ) → TermEnv Γ Δ → LFPNumTerm Γ

/-- String-valued terms in the vocabulary `ℒ_FP` of `VPV`: string variables, open-formula string
comprehension `compStr t φ` (`F_{φ,t}`) with `ℒ_A^2` bound `t`, and Cobham limited recursion
`limRec G H t` (`F_{G,H,t}`) with `ℒ_A^2` length bound `t`. -/
inductive LFPStrTerm : List Sort2 → Type
  | svar {Γ : List Sort2} : ScopedVar Γ .str → LFPStrTerm Γ
  | compStr {Γ Δ : List Sort2} :
      L2NumTerm Δ → OpenFormula (.num :: Δ) → TermEnv Γ Δ → LFPStrTerm Γ
  | limRec {Γ Δ : List Sort2} :
      LFPStrTerm Δ → LFPStrTerm (.num :: .str :: Δ) → L2NumTerm (.num :: Δ) →
      LFPNumTerm Γ → TermEnv Γ Δ → LFPStrTerm Γ

/-- Quantifier-free (open) formulas over the vocabulary `ℒ_FP`. -/
inductive OpenFormula : List Sort2 → Type
  | eqNum {Γ : List Sort2} : LFPNumTerm Γ → LFPNumTerm Γ → OpenFormula Γ
  | eqStr {Γ : List Sort2} : LFPStrTerm Γ → LFPStrTerm Γ → OpenFormula Γ
  | leNum {Γ : List Sort2} : LFPNumTerm Γ → LFPNumTerm Γ → OpenFormula Γ
  | bit {Γ : List Sort2} : LFPStrTerm Γ → LFPNumTerm Γ → OpenFormula Γ
  | not {Γ : List Sort2} : OpenFormula Γ → OpenFormula Γ
  | and {Γ : List Sort2} : OpenFormula Γ → OpenFormula Γ → OpenFormula Γ
  | or {Γ : List Sort2} : OpenFormula Γ → OpenFormula Γ → OpenFormula Γ
  | imp {Γ : List Sort2} : OpenFormula Γ → OpenFormula Γ → OpenFormula Γ

/-- Argument tuple assigning an `ℒ_FP` term over `Γ` to each variable of `Δ`. -/
inductive TermEnv : List Sort2 → List Sort2 → Type
  | nil {Γ : List Sort2} : TermEnv Γ []
  | consNum {Γ Δ : List Sort2} : LFPNumTerm Γ → TermEnv Γ Δ → TermEnv Γ (.num :: Δ)
  | consStr {Γ Δ : List Sort2} : LFPStrTerm Γ → TermEnv Γ Δ → TermEnv Γ (.str :: Δ)

end

/-- Embed a base `ℒ_A^2` number term into `ℒ_FP`. -/
@[expose] def L2NumTerm.toLFP {Γ : List Sort2} : L2NumTerm Γ → LFPNumTerm Γ
  | .var v => .var v
  | .zero => .zero
  | .one => .one
  | .add a b => .add a.toLFP b.toLFP
  | .mul a b => .mul a.toLFP b.toLFP
  | .len v => .len (.svar v)

/-- Bounded-quantifier formulas `Σ₀ᴮ(ℒ_FP)`: no string quantifiers, and all number quantifiers
bounded by `ℒ_FP` number terms (`∀ z < t`, `∃ z < t`). -/
inductive Sigma0BFormula : List Sort2 → Type
  | eqNum {Γ : List Sort2} : LFPNumTerm Γ → LFPNumTerm Γ → Sigma0BFormula Γ
  | eqStr {Γ : List Sort2} : LFPStrTerm Γ → LFPStrTerm Γ → Sigma0BFormula Γ
  | leNum {Γ : List Sort2} : LFPNumTerm Γ → LFPNumTerm Γ → Sigma0BFormula Γ
  | bit {Γ : List Sort2} : LFPStrTerm Γ → LFPNumTerm Γ → Sigma0BFormula Γ
  | not {Γ : List Sort2} : Sigma0BFormula Γ → Sigma0BFormula Γ
  | and {Γ : List Sort2} : Sigma0BFormula Γ → Sigma0BFormula Γ → Sigma0BFormula Γ
  | or {Γ : List Sort2} : Sigma0BFormula Γ → Sigma0BFormula Γ → Sigma0BFormula Γ
  | imp {Γ : List Sort2} : Sigma0BFormula Γ → Sigma0BFormula Γ → Sigma0BFormula Γ
  | bAll {Γ : List Sort2} : LFPNumTerm Γ → Sigma0BFormula (.num :: Γ) → Sigma0BFormula Γ
  | bEx {Γ : List Sort2} : LFPNumTerm Γ → Sigma0BFormula (.num :: Γ) → Sigma0BFormula Γ

/-! #### Renaming, `ℒ_A^2` Term Bounding, and Open Translation -/

private abbrev Ren (Γ Δ : List Sort2) : Type := ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s

private def renSkip {Δ : List Sort2} : Ren (.num :: Δ) (.num :: .num :: Δ)
  | _, .here => .here
  | _, .there w => .there (.there w)

mutual

/-- Rename free variables in an `ℒ_FP` number term along a sort-preserving variable map. -/
@[expose] def LFPNumTerm.ren {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) : LFPNumTerm Γ → LFPNumTerm Δ
  | .var v => .var (r v)
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.ren r) (b.ren r)
  | .mul a b => .mul (a.ren r) (b.ren r)
  | .pd a => .pd (a.ren r)
  | .len T => .len (T.ren r)
  | .fSE X Y => .fSE (X.ren r) (Y.ren r)
  | .minNum t φ args => .minNum t φ (args.ren r)

/-- Rename free variables in an `ℒ_FP` string term along a sort-preserving variable map. -/
@[expose] def LFPStrTerm.ren {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) : LFPStrTerm Γ → LFPStrTerm Δ
  | .svar v => .svar (r v)
  | .compStr t φ args => .compStr t φ (args.ren r)
  | .limRec G H t y args => .limRec G H t (y.ren r) (args.ren r)

/-- Rename free variables in an argument tuple `TermEnv Γ Δ` along a sort-preserving variable
map. -/
@[expose] def TermEnv.ren {Γ Γ' Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Γ' s) : TermEnv Γ Δ → TermEnv Γ' Δ
  | .nil => .nil
  | .consNum t σ => .consNum (t.ren r) (σ.ren r)
  | .consStr T σ => .consStr (T.ren r) (σ.ren r)

end

private def OpenFormula.ren {Γ Δ : List Sort2} (r : Ren Γ Δ) : OpenFormula Γ → OpenFormula Δ
  | .eqNum a b => .eqNum (a.ren r) (b.ren r)
  | .eqStr T U => .eqStr (T.ren r) (U.ren r)
  | .leNum a b => .leNum (a.ren r) (b.ren r)
  | .bit T a => .bit (T.ren r) (a.ren r)
  | .not φ => .not (φ.ren r)
  | .and φ ψ => .and (φ.ren r) (ψ.ren r)
  | .or φ ψ => .or (φ.ren r) (ψ.ren r)
  | .imp φ ψ => .imp (φ.ren r) (ψ.ren r)

/-- The identity argument tuple mapping each variable of `Γ` to itself. -/
@[expose] def TermEnv.id : (Γ : List Sort2) → TermEnv Γ Γ
  | [] => .nil
  | .num :: Γ => .consNum (.var .here) ((TermEnv.id Γ).ren fun v => .there v)
  | .str :: Γ => .consStr (.svar .here) ((TermEnv.id Γ).ren fun v => .there v)

/-- Substitute each variable in an `ℒ_A^2` term by its syntactic `ℒ_A^2` upper bound. -/
@[expose] def L2NumTerm.substBound {Γ Δ : List Sort2}
    (β : ScopedEnv (fun _ => L2NumTerm Γ) Δ) : L2NumTerm Δ → L2NumTerm Γ
  | .var v => β v
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.substBound β) (b.substBound β)
  | .mul a b => .mul (a.substBound β) (b.substBound β)
  | .len v => β v

mutual

/-- Syntactic `ℒ_A^2` polynomial upper bound on an `ℒ_FP` number term. -/
@[expose] def LFPNumTerm.bound {Γ : List Sort2} : LFPNumTerm Γ → L2NumTerm Γ
  | .var v => .var v
  | .zero => .zero
  | .one => .one
  | .add a b => .add a.bound b.bound
  | .mul a b => .mul a.bound b.bound
  | .pd a => a.bound
  | .len T => T.lenBound
  | .fSE X _ => X.lenBound
  | .minNum t _ args => t.substBound args.bound

/-- Syntactic `ℒ_A^2` polynomial upper bound on the length `|T|` of an `ℒ_FP` string term `T`. -/
@[expose] def LFPStrTerm.lenBound {Γ : List Sort2} : LFPStrTerm Γ → L2NumTerm Γ
  | .svar v => .len v
  | .compStr t _ args => t.substBound args.bound
  | .limRec G _ t y args =>
    .add (G.lenBound.substBound args.bound)
      (t.substBound (ScopedEnv.cons y.bound args.bound))

/-- Pointwise `ℒ_A^2` polynomial upper bounds for an argument tuple `TermEnv Γ Δ`. -/
@[expose] def TermEnv.bound {Γ : List Sort2} :
    {Δ : List Sort2} → TermEnv Γ Δ → ScopedEnv (fun _ => L2NumTerm Γ) Δ
  | [], .nil => ScopedEnv.empty
  | .num :: _, .consNum a σ => ScopedEnv.cons a.bound σ.bound
  | .str :: _, .consStr T σ => ScopedEnv.cons T.lenBound σ.bound

end

/-- Translate any `Σ₀ᴮ(ℒ_FP)` formula `φ` to an open `ℒ_FP`-formula `φ⁺` by eliminating each
bounded quantifier `∀ z < u` and `∃ z < u` via `minNum` bounded by the `ℒ_A^2` upper bound
`u.bound` (Cook–Nguyen, §8.1 Lemma 8.3). -/
@[expose] def Sigma0BFormula.toOpen {Γ : List Sort2} : Sigma0BFormula Γ → OpenFormula Γ
  | .eqNum a b => .eqNum a b
  | .eqStr T U => .eqStr T U
  | .leNum a b => .leNum a b
  | .bit T a => .bit T a
  | .not φ => .not φ.toOpen
  | .and φ ψ => .and φ.toOpen ψ.toOpen
  | .or φ ψ => .or φ.toOpen ψ.toOpen
  | .imp φ ψ => .imp φ.toOpen ψ.toOpen
  | .bAll u φ =>
    let b := u.bound
    let guard : OpenFormula (.num :: Γ) :=
      .not (.leNum (u.ren fun v => .there v) (.var .here))
    .eqNum (.minNum b (.and guard (.not φ.toOpen)) (TermEnv.id Γ)) b.toLFP
  | .bEx u φ =>
    let b := u.bound
    let guard : OpenFormula (.num :: Γ) :=
      .not (.leNum (u.ren fun v => .there v) (.var .here))
    .not (.eqNum (.minNum b (.and guard φ.toOpen) (TermEnv.id Γ)) b.toLFP)

/-! ### 2. Two-Sorted Interpretations and Semantics -/

universe u

/-- Carrier type for sort `s` given number carrier `N` and string carrier `S`. -/
@[expose] def SortCarrier (N S : Type u) : Sort2 → Type u
  | .num => N
  | .str => S

/-- Two-sorted variable assignment mapping each variable of `Γ` to `(N, S)` via `ScopedEnv`. -/
abbrev Env (N S : Type u) (Γ : List Sort2) : Type u :=
  ScopedEnv (SortCarrier N S) Γ

private def envPull {N S : Type u} {Γ Δ : List Sort2}
    (r : Ren Γ Δ) (ρ : Env N S Δ) : Env N S Γ :=
  ⟨fun v => ρ (r v)⟩

/-- Raw two-sorted interpretation of Cook and Nguyen's vocabulary `ℒ_FP`. -/
structure LFPInterp : Type (u + 1) where
  /-- Carrier of the number sort. -/
  Num : Type u
  /-- Carrier of the finite-string sort. -/
  Str : Type u
  /-- Number constant `0`. -/
  zero : Num
  /-- Number constant `1`. -/
  one : Num
  /-- Addition `+` on numbers. -/
  add : Num → Num → Num
  /-- Multiplication `·` on numbers. -/
  mul : Num → Num → Num
  /-- Predecessor `pd` on numbers. -/
  pd : Num → Num
  /-- Order relation `≤` on numbers. -/
  le : Num → Num → Prop
  /-- String-length function `|X|`. -/
  len : Str → Num
  /-- String-extensionality witness function `f_SE(X, Y)`. -/
  fSE : Str → Str → Num
  /-- Bit-membership relation `X(y)`. -/
  bit : Str → Num → Prop
  /-- Interpretation of the open comprehension string function `F_{φ,t}`. -/
  compStrVal : {Δ : List Sort2} → L2NumTerm Δ → OpenFormula (.num :: Δ) →
    Env Num Str Δ → Str
  /-- Interpretation of the open bounded-minimization number function `f_{φ,t}`. -/
  minNumVal : {Δ : List Sort2} → L2NumTerm Δ → OpenFormula (.num :: Δ) →
    Env Num Str Δ → Num
  /-- Interpretation of the Cobham limited-recursion string function `F_{G,H,t}`. -/
  limRecVal : {Δ : List Sort2} → LFPStrTerm Δ → LFPStrTerm (.num :: .str :: Δ) →
    L2NumTerm (.num :: Δ) → Num → Env Num Str Δ → Str

/-- Strict inequality `x < y`, abbreviating `x ≤ y ∧ x ≠ y`. -/
@[expose] def LFPInterp.lt (I : LFPInterp.{u}) (x y : I.Num) : Prop :=
  I.le x y ∧ x ≠ y

/-- Evaluate an `ℒ_A^2` number term in `I`. -/
@[expose] def L2NumTerm.eval (I : LFPInterp.{u}) {Γ : List Sort2} :
    L2NumTerm Γ → Env I.Num I.Str Γ → I.Num
  | .var v, ρ => ρ v
  | .zero, _ => I.zero
  | .one, _ => I.one
  | .add a b, ρ => I.add (a.eval I ρ) (b.eval I ρ)
  | .mul a b, ρ => I.mul (a.eval I ρ) (b.eval I ρ)
  | .len v, ρ => I.len (ρ v)

mutual

/-- Evaluate an `ℒ_FP` number term in `I`. -/
@[expose] def LFPNumTerm.eval (I : LFPInterp.{u}) {Γ : List Sort2} :
    LFPNumTerm Γ → Env I.Num I.Str Γ → I.Num
  | .var v, ρ => ρ v
  | .zero, _ => I.zero
  | .one, _ => I.one
  | .add a b, ρ => I.add (a.eval I ρ) (b.eval I ρ)
  | .mul a b, ρ => I.mul (a.eval I ρ) (b.eval I ρ)
  | .pd a, ρ => I.pd (a.eval I ρ)
  | .len T, ρ => I.len (T.eval I ρ)
  | .fSE X Y, ρ => I.fSE (X.eval I ρ) (Y.eval I ρ)
  | .minNum t φ args, ρ => I.minNumVal t φ (args.eval I ρ)

/-- Evaluate an `ℒ_FP` string term in `I`. -/
@[expose] def LFPStrTerm.eval (I : LFPInterp.{u}) {Γ : List Sort2} :
    LFPStrTerm Γ → Env I.Num I.Str Γ → I.Str
  | .svar v, ρ => ρ v
  | .compStr t φ args, ρ => I.compStrVal t φ (args.eval I ρ)
  | .limRec G H t y args, ρ => I.limRecVal G H t (y.eval I ρ) (args.eval I ρ)

/-- Evaluate an argument tuple `TermEnv Γ Δ` to a semantic environment over `Δ`. -/
@[expose] def TermEnv.eval (I : LFPInterp.{u}) {Γ : List Sort2} :
    {Δ : List Sort2} → TermEnv Γ Δ → Env I.Num I.Str Γ → Env I.Num I.Str Δ
  | [], .nil, _ => ScopedEnv.empty
  | .num :: _, .consNum t σ, ρ => ScopedEnv.cons (t.eval I ρ) (σ.eval I ρ)
  | .str :: _, .consStr T σ, ρ => ScopedEnv.cons (T.eval I ρ) (σ.eval I ρ)

end

/-- Satisfaction of an open `ℒ_FP`-formula in `I`. -/
@[expose] def OpenFormula.Realize (I : LFPInterp.{u}) {Γ : List Sort2} :
    OpenFormula Γ → Env I.Num I.Str Γ → Prop
  | .eqNum a b, ρ => a.eval I ρ = b.eval I ρ
  | .eqStr T U, ρ => T.eval I ρ = U.eval I ρ
  | .leNum a b, ρ => I.le (a.eval I ρ) (b.eval I ρ)
  | .bit T a, ρ => I.bit (T.eval I ρ) (a.eval I ρ)
  | .not φ, ρ => ¬ φ.Realize I ρ
  | .and φ ψ, ρ => φ.Realize I ρ ∧ ψ.Realize I ρ
  | .or φ ψ, ρ => φ.Realize I ρ ∨ ψ.Realize I ρ
  | .imp φ ψ, ρ => φ.Realize I ρ → ψ.Realize I ρ

/-- Satisfaction of a `Σ₀ᴮ(ℒ_FP)` formula in `I`. -/
@[expose] def Sigma0BFormula.Realize (I : LFPInterp.{u}) {Γ : List Sort2} :
    Sigma0BFormula Γ → Env I.Num I.Str Γ → Prop
  | .eqNum a b, ρ => a.eval I ρ = b.eval I ρ
  | .eqStr T U, ρ => T.eval I ρ = U.eval I ρ
  | .leNum a b, ρ => I.le (a.eval I ρ) (b.eval I ρ)
  | .bit T a, ρ => I.bit (T.eval I ρ) (a.eval I ρ)
  | .not φ, ρ => ¬ φ.Realize I ρ
  | .and φ ψ, ρ => φ.Realize I ρ ∧ ψ.Realize I ρ
  | .or φ ψ, ρ => φ.Realize I ρ ∨ ψ.Realize I ρ
  | .imp φ ψ, ρ => φ.Realize I ρ → ψ.Realize I ρ
  | .bAll t φ, ρ => ∀ z : I.Num, I.lt z (t.eval I ρ) → φ.Realize I (ScopedEnv.cons z ρ)
  | .bEx t φ, ρ => ∃ z : I.Num, I.lt z (t.eval I ρ) ∧ φ.Realize I (ScopedEnv.cons z ρ)

/-- Embedding an `ℒ_A^2` term into `ℒ_FP` preserves evaluation. -/
@[simp]
theorem L2NumTerm.eval_toLFP (I : LFPInterp.{u}) {Γ : List Sort2}
    (t : L2NumTerm Γ) (ρ : Env I.Num I.Str Γ) :
    t.toLFP.eval I ρ = t.eval I ρ := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add _ _ iha ihb | mul _ _ iha ihb => simp only [toLFP, LFPNumTerm.eval, eval, iha, ihb]

mutual

private theorem LFPNumTerm.eval_ren (I : LFPInterp.{u}) {Γ Δ : List Sort2} (r : Ren Γ Δ)
    (t : LFPNumTerm Γ) (ρ : Env I.Num I.Str Δ) :
    (t.ren r).eval I ρ = t.eval I (envPull r ρ) := by
  match t with
  | .var _ | .zero | .one => rfl
  | .add a b => simp only [LFPNumTerm.ren, LFPNumTerm.eval, a.eval_ren I r ρ, b.eval_ren I r ρ]
  | .mul a b => simp only [LFPNumTerm.ren, LFPNumTerm.eval, a.eval_ren I r ρ, b.eval_ren I r ρ]
  | .pd a => simp only [LFPNumTerm.ren, LFPNumTerm.eval, a.eval_ren I r ρ]
  | .len T => simp only [LFPNumTerm.ren, LFPNumTerm.eval, T.eval_ren I r ρ]
  | .fSE X Y => simp only [LFPNumTerm.ren, LFPNumTerm.eval, X.eval_ren I r ρ, Y.eval_ren I r ρ]
  | .minNum _ _ args => simp only [LFPNumTerm.ren, LFPNumTerm.eval, args.eval_ren I r ρ]

private theorem LFPStrTerm.eval_ren (I : LFPInterp.{u}) {Γ Δ : List Sort2} (r : Ren Γ Δ)
    (T : LFPStrTerm Γ) (ρ : Env I.Num I.Str Δ) :
    (T.ren r).eval I ρ = T.eval I (envPull r ρ) := by
  match T with
  | .svar _ => rfl
  | .compStr _ _ args => simp only [LFPStrTerm.ren, LFPStrTerm.eval, args.eval_ren I r ρ]
  | .limRec _ _ _ y args =>
    simp only [LFPStrTerm.ren, LFPStrTerm.eval, y.eval_ren I r ρ, args.eval_ren I r ρ]

private theorem TermEnv.eval_ren (I : LFPInterp.{u}) {Γ Γ' Δ : List Sort2} (r : Ren Γ Γ')
    (σ : TermEnv Γ Δ) (ρ : Env I.Num I.Str Γ') :
    (σ.ren r).eval I ρ = σ.eval I (envPull r ρ) := by
  match σ with
  | .nil => rfl
  | .consNum t σ' =>
    simp only [TermEnv.ren, TermEnv.eval, t.eval_ren I r ρ, σ'.eval_ren I r ρ]
  | .consStr T σ' =>
    simp only [TermEnv.ren, TermEnv.eval, T.eval_ren I r ρ, σ'.eval_ren I r ρ]

end

private theorem OpenFormula.realize_ren (I : LFPInterp.{u}) {Γ Δ : List Sort2} (r : Ren Γ Δ)
    (φ : OpenFormula Γ) (ρ : Env I.Num I.Str Δ) :
    (φ.ren r).Realize I ρ ↔ φ.Realize I (envPull r ρ) := by
  match φ with
  | .eqNum a b | .leNum a b =>
    simp only [OpenFormula.ren, OpenFormula.Realize, a.eval_ren I r ρ, b.eval_ren I r ρ]
  | .eqStr T U =>
    simp only [OpenFormula.ren, OpenFormula.Realize, T.eval_ren I r ρ, U.eval_ren I r ρ]
  | .bit T a =>
    simp only [OpenFormula.ren, OpenFormula.Realize, T.eval_ren I r ρ, a.eval_ren I r ρ]
  | .not ψ => simp only [OpenFormula.ren, OpenFormula.Realize, ψ.realize_ren I r ρ]
  | .and ψ χ | .or ψ χ | .imp ψ χ =>
    simp only [OpenFormula.ren, OpenFormula.Realize, ψ.realize_ren I r ρ, χ.realize_ren I r ρ]

private theorem OpenFormula.realize_renSkip (I : LFPInterp.{u}) {Δ : List Sort2}
    (φ : OpenFormula (.num :: Δ)) (z y : I.Num) (ρ : Env I.Num I.Str Δ) :
    (φ.ren renSkip).Realize I (ScopedEnv.cons z (ScopedEnv.cons y ρ)) ↔
      φ.Realize I (ScopedEnv.cons z ρ) := by
  rw [φ.realize_ren]
  have hpull : envPull renSkip (ScopedEnv.cons (i := .num) z (ScopedEnv.cons (i := .num) y ρ)) =
      ScopedEnv.cons (i := .num) z ρ := by
    ext s v; cases v <;> rfl
  rw [hpull]

private theorem TermEnv.eval_id (I : LFPInterp.{u}) (Γ : List Sort2) (ρ : Env I.Num I.Str Γ) :
  (TermEnv.id Γ).eval I ρ = ρ := by
  induction Γ with
  | nil => ext s v; cases v
  | cons t Γ ih =>
    cases t <;> {
      ext s v
      cases v with
      | here => rfl
      | there w =>
        simp only [TermEnv.id, TermEnv.eval, TermEnv.eval_ren, ih (envPull (fun v => .there v) ρ)]
        rfl
    }

/-! ### 3. The Universal Theory `VPV` and Its Derived Schemes -/

/-- A two-sorted model of Cook and Nguyen's universal bounded arithmetic theory `VPV`
([CookNguyen2010], Chapters 5 and 8; §5.6 eqs. (5.37)–(5.41) and §8.1 Definitions 8.1–8.2).

The axioms are strictly universal: `B1`–`B11`, `L1`, `L2` from `2-BASIC`, the predecessor axioms
`B12'` and `B12''` (5.39), the `fSE` defining axioms (5.40) and `SE'` (5.41), the bit-defining
axiom (5.37) for each open comprehension function `F_{φ,t}` with `ℒ_A^2` bound `t`, the defining
axiom (5.38) for each open minimization function `f_{φ,t}` with `ℒ_A^2` bound `t`, and the Cobham
limited-recursion axioms (8.1)–(8.2) for each `F_{G,H,t}` with `ℒ_A^2` bound `t`. -/
structure VPVModel : Type (u + 1) extends LFPInterp.{u} where
  /-- Axiom `B1`: `x + 1 ≠ 0`. -/
  b1 : ∀ x : Num, add x one ≠ zero
  /-- Axiom `B2`: `x + 1 = y + 1 → x = y`. -/
  b2 : ∀ x y : Num, add x one = add y one → x = y
  /-- Axiom `B3`: `x + 0 = x`. -/
  b3 : ∀ x : Num, add x zero = x
  /-- Axiom `B4`: `x + (y + 1) = (x + y) + 1`. -/
  b4 : ∀ x y : Num, add x (add y one) = add (add x y) one
  /-- Axiom `B5`: `x · 0 = 0`. -/
  b5 : ∀ x : Num, mul x zero = zero
  /-- Axiom `B6`: `x · (y + 1) = (x · y) + x`. -/
  b6 : ∀ x y : Num, mul x (add y one) = add (mul x y) x
  /-- Axiom `B7`: `x ≤ y ∧ y ≤ x → x = y`. -/
  b7 : ∀ x y : Num, le x y → le y x → x = y
  /-- Axiom `B8`: `x ≤ x + y`. -/
  b8 : ∀ x y : Num, le x (add x y)
  /-- Axiom `B9`: `0 ≤ x`. -/
  b9 : ∀ x : Num, le zero x
  /-- Axiom `B10`: `x ≤ y ∨ y ≤ x`. -/
  b10 : ∀ x y : Num, le x y ∨ le y x
  /-- Axiom `B11`: `x ≤ y ↔ x < y + 1`. -/
  b11 : ∀ x y : Num, le x y ↔ toLFPInterp.lt x (add y one)
  /-- Axiom `B12'` (5.39): `pd(0) = 0`. -/
  b12' : pd zero = zero
  /-- Axiom `B12''` (5.39): `x ≠ 0 → pd(x) + 1 = x`. -/
  b12'' : ∀ x : Num, x ≠ zero → add (pd x) one = x
  /-- Axiom `L1`: `X(y) → y < |X|`. -/
  l1 : ∀ (X : Str) (y : Num), bit X y → toLFPInterp.lt y (len X)
  /-- Axiom `L2`: `y + 1 = |X| → X(y)`. -/
  l2 : ∀ (X : Str) (y : Num), add y one = len X → bit X y
  /-- Defining axiom (5.40) of `f_SE`, upper bound: `f_SE(X, Y) ≤ |X|`. -/
  fSE_le : ∀ X Y : Str, le (fSE X Y) (len X)
  /-- Defining axiom (5.40) of `f_SE`, witness:
  `f_SE(X, Y) < |X| → ¬(X(f_SE(X, Y)) ↔ Y(f_SE(X, Y)))`. -/
  fSE_diff : ∀ X Y : Str, toLFPInterp.lt (fSE X Y) (len X) →
    ¬ (bit X (fSE X Y) ↔ bit Y (fSE X Y))
  /-- Defining axiom (5.40) of `f_SE`, minimality: `z < f_SE(X, Y) → (X(z) ↔ Y(z))`. -/
  fSE_minimal : ∀ (X Y : Str) (z : Num), toLFPInterp.lt z (fSE X Y) → (bit X z ↔ bit Y z)
  /-- Axiom `SE'` (5.41): `|X| = |Y| ∧ f_SE(X, Y) = |X| → X = Y`. -/
  se' : ∀ X Y : Str, len X = len Y → fSE X Y = len X → X = Y
  /-- Bit-defining axiom (5.37) of open comprehension: `F_{φ,t}(ρ)(z) ↔ z < t(ρ) ∧ φ(z, ρ)`. -/
  compStr_bit : ∀ {Δ : List Sort2} (t : L2NumTerm Δ) (φ : OpenFormula (.num :: Δ))
    (ρ : Env Num Str Δ) (z : Num),
    bit (compStrVal t φ ρ) z ↔
      toLFPInterp.lt z (t.eval toLFPInterp ρ) ∧ φ.Realize toLFPInterp (ScopedEnv.cons z ρ)
  /-- Defining axiom (5.38) of open minimization, upper bound: `f_{φ,t}(ρ) ≤ t(ρ)`. -/
  minNum_le : ∀ {Δ : List Sort2} (t : L2NumTerm Δ) (φ : OpenFormula (.num :: Δ))
    (ρ : Env Num Str Δ), le (minNumVal t φ ρ) (t.eval toLFPInterp ρ)
  /-- Defining axiom (5.38) of open minimization, witness:
  `f_{φ,t}(ρ) < t(ρ) → φ(f_{φ,t}(ρ), ρ)`. -/
  minNum_sat : ∀ {Δ : List Sort2} (t : L2NumTerm Δ) (φ : OpenFormula (.num :: Δ))
    (ρ : Env Num Str Δ),
    toLFPInterp.lt (minNumVal t φ ρ) (t.eval toLFPInterp ρ) →
      φ.Realize toLFPInterp (ScopedEnv.cons (minNumVal t φ ρ) ρ)
  /-- Defining axiom (5.38) of open minimization, minimality: `z < f_{φ,t}(ρ) → ¬φ(z, ρ)`. -/
  minNum_minimal : ∀ {Δ : List Sort2} (t : L2NumTerm Δ) (φ : OpenFormula (.num :: Δ))
    (ρ : Env Num Str Δ) (z : Num),
    toLFPInterp.lt z (minNumVal t φ ρ) → ¬ φ.Realize toLFPInterp (ScopedEnv.cons z ρ)
  /-- Base equation (8.1) of Cobham limited recursion: `F_{G,H,t}(0, ρ) = G(ρ)`. -/
  limRec_zero : ∀ {Δ : List Sort2} (G : LFPStrTerm Δ) (H : LFPStrTerm (.num :: .str :: Δ))
    (t : L2NumTerm (.num :: Δ)) (ρ : Env Num Str Δ),
    limRecVal G H t zero ρ = G.eval toLFPInterp ρ
  /-- Step equation (8.2) of Cobham limited recursion: `F_{G,H,t}(k + 1, ρ)` is the `< t(k, ρ)`
  prefix truncation `(H(k, F_{G,H,t}(k, ρ), ρ))^{< t(k, ρ)}` (Cook–Nguyen, eq. (6.5)). -/
  limRec_succ : ∀ {Δ : List Sort2} (G : LFPStrTerm Δ) (H : LFPStrTerm (.num :: .str :: Δ))
    (t : L2NumTerm (.num :: Δ)) (k : Num) (ρ : Env Num Str Δ) (z : Num),
    bit (limRecVal G H t (add k one) ρ) z ↔
      toLFPInterp.lt z (t.eval toLFPInterp (ScopedEnv.cons k ρ)) ∧
        bit (H.eval toLFPInterp (ScopedEnv.cons k (ScopedEnv.cons (limRecVal G H t k ρ) ρ))) z

namespace VPVModel

variable (M : VPVModel.{u})

private theorem le_refl (x : M.Num) : M.le x x :=
  (M.b10 x x).elim id id

private theorem lt_succ_self (x : M.Num) : M.lt x (M.add x M.one) :=
  (M.b11 x x).mp (M.le_refl x)

private theorem not_lt_of_le {x y : M.Num} (h : M.le x y) : ¬ M.lt y x :=
  fun hlt => hlt.2 (M.b7 y x hlt.1 h)

private theorem not_le_of_lt {x y : M.Num} (h : M.lt x y) : ¬ M.le y x :=
  fun hle => h.2 (M.b7 x y h.1 hle)

private theorem not_le_iff_lt {x y : M.Num} : ¬ M.le x y ↔ M.lt y x :=
  ⟨fun h => (M.b10 x y).elim (fun hxy => absurd hxy h)
    fun hyx => ⟨hyx, fun heq => h (heq ▸ M.le_refl x)⟩, M.not_le_of_lt⟩

private theorem not_lt_iff_le {x y : M.Num} : ¬ M.lt x y ↔ M.le y x := by
  refine ⟨fun h => ?_, M.not_lt_of_le⟩
  rcases M.b10 x y with hxy | hyx
  · by_cases heq : x = y
    · exact heq ▸ M.le_refl x
    · exact absurd ⟨hxy, heq⟩ h
  · exact hyx

private theorem eq_zero_of_le_zero {x : M.Num} (h : M.le x M.zero) : x = M.zero :=
  M.b7 x M.zero h (M.b9 x)

private theorem succ_le_of_lt {x y : M.Num} (h : M.lt x y) : M.le (M.add x M.one) y :=
  M.not_lt_iff_le.mp fun hy => M.not_le_of_lt h ((M.b11 y x).mpr hy)

/-- `pd(x) ≤ x` in every `VPVModel`. -/
theorem pd_le (x : M.Num) : M.le (M.pd x) x := by
  by_cases hx : x = M.zero
  · rw [hx, M.b12']
    exact M.le_refl M.zero
  · simpa only [M.b12'' x hx] using M.b8 (M.pd x) M.one
scoped grind_pattern pd_le => M.pd x

/-- Derived `2-BASIC` predecessor axiom `B12`: `x ≠ 0 → ∃ y ≤ x, y + 1 = x`, witnessed by `pd(x)`
(Cook–Nguyen, §5.6 Theorem 5.71). -/
theorem b12 {x : M.Num} (hx : x ≠ M.zero) : ∃ y : M.Num, M.le y x ∧ M.add y M.one = x :=
  ⟨M.pd x, M.pd_le x, M.b12'' x hx⟩

/-- Derived `2-BASIC` string-extensionality axiom `SE`, proved from (5.40) and `SE'` (5.41)
(Cook–Nguyen, §5.6 Theorem 5.71). -/
theorem se {X Y : M.Str} (hlen : M.len X = M.len Y)
    (hbits : ∀ i : M.Num, M.lt i (M.len X) → (M.bit X i ↔ M.bit Y i)) : X = Y := by
  refine M.se' X Y hlen (M.b7 _ _ (M.fSE_le X Y) (M.not_lt_iff_le.mp fun hlt => ?_))
  exact M.fSE_diff X Y hlt (hbits (M.fSE X Y) hlt)

private theorem len_le_of_bit_imp_lt {X : M.Str} {b : M.Num}
    (h : ∀ z : M.Num, M.bit X z → M.lt z b) : M.le (M.len X) b := by
  by_cases h0 : M.len X = M.zero
  · exact h0 ▸ M.b9 b
  · have hk := M.b12'' (M.len X) h0
    exact hk ▸ M.succ_le_of_lt (h (M.pd (M.len X)) (M.l2 X _ hk))

/-- Derived length bound `|F_{φ,t}(ρ)| ≤ t(ρ)` for open string comprehension. -/
theorem compStr_len_le {Δ : List Sort2} (t : L2NumTerm Δ) (φ : OpenFormula (.num :: Δ))
    (ρ : Env M.Num M.Str Δ) :
    M.le (M.len (M.compStrVal t φ ρ)) (t.eval M.toLFPInterp ρ) :=
  M.len_le_of_bit_imp_lt fun z hz => ((M.compStr_bit t φ ρ z).mp hz).1

/-- Derived length bound `|F_{G,H,t}(k + 1, ρ)| ≤ t(k, ρ)` for Cobham limited recursion. -/
theorem limRec_succ_len_le {Δ : List Sort2} (G : LFPStrTerm Δ)
    (H : LFPStrTerm (.num :: .str :: Δ)) (t : L2NumTerm (.num :: Δ))
    (k : M.Num) (ρ : Env M.Num M.Str Δ) :
    M.le (M.len (M.limRecVal G H t (M.add k M.one) ρ))
      (t.eval M.toLFPInterp (ScopedEnv.cons k ρ)) :=
  M.len_le_of_bit_imp_lt fun z hz => ((M.limRec_succ G H t k ρ z).mp hz).1

private theorem len_le_of_bit_imp {X Y : M.Str} (h : ∀ i : M.Num, M.bit X i → M.bit Y i) :
    M.le (M.len X) (M.len Y) :=
  M.len_le_of_bit_imp_lt fun z hz => M.l1 Y z (h z hz)

/-- Full bit-extensionality in `M`: two strings with identical bit predicates are equal. -/
theorem str_ext {X Y : M.Str} (h : ∀ i : M.Num, M.bit X i ↔ M.bit Y i) : X = Y :=
  M.se (M.b7 _ _ (M.len_le_of_bit_imp fun i => (h i).mp)
    (M.len_le_of_bit_imp fun i => (h i).mpr)) fun i _ => h i

/-- Open-formula number minimization derived from the `ℒ_A^2`-bounded minimization axiom (5.38)
with bound `y + 1`. -/
private theorem open_min {Δ : List Sort2} (φ : OpenFormula (.num :: Δ))
    (ρ : Env M.Num M.Str Δ) {y : M.Num}
    (hy : φ.Realize M.toLFPInterp (ScopedEnv.cons y ρ)) :
    ∃ x : M.Num, M.le x y ∧ φ.Realize M.toLFPInterp (ScopedEnv.cons x ρ) ∧
      ∀ z : M.Num, M.lt z x → ¬ φ.Realize M.toLFPInterp (ScopedEnv.cons z ρ) := by
  let t : L2NumTerm (.num :: Δ) := .add (.var .here) .one
  let ψ : OpenFormula (.num :: .num :: Δ) := φ.ren renSkip
  let ρ' : Env M.Num M.Str (.num :: Δ) := ScopedEnv.cons y ρ
  let m : M.Num := M.minNumVal t ψ ρ'
  have hm_lt : M.lt m (M.add y M.one) := by
    refine M.not_le_iff_lt.mp fun hle => ?_
    have hm_eq : m = M.add y M.one := M.b7 m _ (M.minNum_le t ψ ρ') hle
    have hy_lt : M.lt y m := hm_eq.symm ▸ M.lt_succ_self y
    exact M.minNum_minimal t ψ ρ' y hy_lt ((φ.realize_renSkip M.toLFPInterp y y ρ).mpr hy)
  refine ⟨m, (M.b11 m y).mpr hm_lt,
    (φ.realize_renSkip M.toLFPInterp m y ρ).mp (M.minNum_sat t ψ ρ' hm_lt), fun z hz hφz => ?_⟩
  exact M.minNum_minimal t ψ ρ' z hz ((φ.realize_renSkip M.toLFPInterp z y ρ).mpr hφz)

/-- Open-formula number induction derived from `open_min` and `B12''`. -/
theorem open_ind {Δ : List Sort2} (φ : OpenFormula (.num :: Δ))
    (ρ : Env M.Num M.Str Δ)
    (h0 : φ.Realize M.toLFPInterp (ScopedEnv.cons M.zero ρ))
    (hstep : ∀ x : M.Num, φ.Realize M.toLFPInterp (ScopedEnv.cons x ρ) →
      φ.Realize M.toLFPInterp (ScopedEnv.cons (M.add x M.one) ρ)) :
    ∀ y : M.Num, φ.Realize M.toLFPInterp (ScopedEnv.cons y ρ) := by
  intro y
  by_contra hny
  obtain ⟨m, _, hnm, hmin⟩ := M.open_min (.not φ) ρ (y := y) hny
  have hm0 : m ≠ M.zero := fun h => hnm (h ▸ h0)
  have hk := M.b12'' m hm0
  have hk_lt : M.lt (M.pd m) m := by simpa only [hk] using M.lt_succ_self (M.pd m)
  have hφk : φ.Realize M.toLFPInterp (ScopedEnv.cons (M.pd m) ρ) :=
    Classical.not_not.mp (hmin (M.pd m) hk_lt)
  exact hnm (hk ▸ hstep (M.pd m) hφk)

/-- Transitivity of `≤` in `M`, proved by open-formula induction on `z`. -/
theorem le_trans {x y z : M.Num} (hxy : M.le x y) (hyz : M.le y z) : M.le x z := by
  let φ : OpenFormula [.num, .num, .num] :=
    .imp (.leNum (.var (.there (.there .here))) (.var .here))
      (.leNum (.var (.there .here)) (.var .here))
  let ρ : Env M.Num M.Str [.num, .num] := ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty)
  refine M.open_ind φ ρ (fun hy0 => M.eq_zero_of_le_zero hy0 ▸ hxy) (fun k ih hyk1 => ?_) z hyz
  by_cases heq : y = M.add k M.one
  · exact heq ▸ hxy
  · exact ((M.b11 x k).mp (ih ((M.b11 y k).mpr ⟨hyk1, heq⟩))).1

private theorem lt_of_lt_of_le {x y z : M.Num} (hxy : M.lt x y) (hyz : M.le y z) : M.lt x z :=
  ⟨M.le_trans hxy.1 hyz, fun hxz => hxy.2 (M.b7 x y hxy.1 (hxz ▸ hyz))⟩

/-! #### Derived Commutative Semiring Order Laws and `ℒ_A^2` Term Bounds -/

private theorem eq_open_ind (lhs rhs : LFPNumTerm [.num])
    (h0 : lhs.eval M.toLFPInterp (ScopedEnv.cons M.zero ScopedEnv.empty) =
      rhs.eval M.toLFPInterp (ScopedEnv.cons M.zero ScopedEnv.empty))
    (hstep : ∀ k : M.Num,
      lhs.eval M.toLFPInterp (ScopedEnv.cons k ScopedEnv.empty) =
        rhs.eval M.toLFPInterp (ScopedEnv.cons k ScopedEnv.empty) →
      lhs.eval M.toLFPInterp (ScopedEnv.cons (M.add k M.one) ScopedEnv.empty) =
        rhs.eval M.toLFPInterp (ScopedEnv.cons (M.add k M.one) ScopedEnv.empty)) :
    ∀ y : M.Num, lhs.eval M.toLFPInterp (ScopedEnv.cons y ScopedEnv.empty) =
      rhs.eval M.toLFPInterp (ScopedEnv.cons y ScopedEnv.empty) :=
  M.open_ind (.eqNum lhs rhs) ScopedEnv.empty h0 hstep

private theorem eq_open_ind₂ (lhs rhs : LFPNumTerm [.num, .num]) (x : M.Num)
    (h0 : lhs.eval M.toLFPInterp (ScopedEnv.cons M.zero (ScopedEnv.cons x ScopedEnv.empty)) =
      rhs.eval M.toLFPInterp (ScopedEnv.cons M.zero (ScopedEnv.cons x ScopedEnv.empty)))
    (hstep : ∀ k : M.Num,
      lhs.eval M.toLFPInterp (ScopedEnv.cons k (ScopedEnv.cons x ScopedEnv.empty)) =
        rhs.eval M.toLFPInterp (ScopedEnv.cons k (ScopedEnv.cons x ScopedEnv.empty)) →
      lhs.eval M.toLFPInterp (ScopedEnv.cons (M.add k M.one) (ScopedEnv.cons x ScopedEnv.empty)) =
        rhs.eval M.toLFPInterp
          (ScopedEnv.cons (M.add k M.one) (ScopedEnv.cons x ScopedEnv.empty))) :
    ∀ y : M.Num, lhs.eval M.toLFPInterp (ScopedEnv.cons y (ScopedEnv.cons x ScopedEnv.empty)) =
      rhs.eval M.toLFPInterp (ScopedEnv.cons y (ScopedEnv.cons x ScopedEnv.empty)) :=
  M.open_ind (.eqNum lhs rhs) (ScopedEnv.cons x ScopedEnv.empty) h0 hstep

private theorem zero_add (y : M.Num) : M.add M.zero y = y :=
  M.eq_open_ind (.add .zero (.var .here)) (.var .here) (M.b3 M.zero)
    (fun k (ih : M.add M.zero k = k) => (M.b4 M.zero k).trans (congrArg (M.add · M.one) ih)) y

private theorem succ_add (x y : M.Num) : M.add (M.add x M.one) y = M.add (M.add x y) M.one :=
  M.eq_open_ind₂ (.add (.add (.var (.there .here)) .one) (.var .here))
    (.add (.add (.var (.there .here)) (.var .here)) .one) x
    (by change M.add (M.add x M.one) M.zero = M.add (M.add x M.zero) M.one; rw [M.b3, M.b3])
    (fun k (ih : M.add (M.add x M.one) k = M.add (M.add x k) M.one) => by
      change M.add (M.add x M.one) (M.add k M.one) = M.add (M.add x (M.add k M.one)) M.one
      rw [M.b4, ih, M.b4]) y

private theorem add_comm (x y : M.Num) : M.add x y = M.add y x :=
  M.eq_open_ind₂ (.add (.var (.there .here)) (.var .here))
    (.add (.var .here) (.var (.there .here))) x
    ((M.b3 x).trans (M.zero_add x).symm)
    (fun k (ih : M.add x k = M.add k x) => by
      change M.add x (M.add k M.one) = M.add (M.add k M.one) x
      rw [M.b4, ih, M.succ_add]) y

private theorem add_assoc (x y z : M.Num) :
    M.add (M.add x y) z = M.add x (M.add y z) :=
  M.open_ind
    (.eqNum (.add (.add (.var (.there .here)) (.var (.there (.there .here)))) (.var .here))
      (.add (.var (.there .here)) (.add (.var (.there (.there .here))) (.var .here))))
    (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty))
    (by change M.add (M.add x y) M.zero = M.add x (M.add y M.zero); rw [M.b3, M.b3])
    (fun k (ih : M.add (M.add x y) k = M.add x (M.add y k)) => by
      change M.add (M.add x y) (M.add k M.one) = M.add x (M.add y (M.add k M.one))
      rw [M.b4, M.b4, ih, M.b4]) z

private theorem zero_mul (y : M.Num) : M.mul M.zero y = M.zero :=
  M.eq_open_ind (.mul .zero (.var .here)) .zero (M.b5 M.zero)
    (fun k (ih : M.mul M.zero k = M.zero) => by
      change M.mul M.zero (M.add k M.one) = M.zero
      rw [M.b6, ih, M.b3]) y

private theorem succ_mul (x y : M.Num) :
    M.mul (M.add x M.one) y = M.add (M.mul x y) y :=
  M.eq_open_ind₂ (.mul (.add (.var (.there .here)) .one) (.var .here))
    (.add (.mul (.var (.there .here)) (.var .here)) (.var .here)) x
    (by change M.mul (M.add x M.one) M.zero = M.add (M.mul x M.zero) M.zero
        rw [M.b5, M.b5, M.b3])
    (fun k (ih : M.mul (M.add x M.one) k = M.add (M.mul x k) k) => by
      change M.mul (M.add x M.one) (M.add k M.one) =
        M.add (M.mul x (M.add k M.one)) (M.add k M.one)
      rw [M.b6, ih, M.b6, M.add_assoc, M.add_assoc, ← M.add_assoc k x M.one,
        M.add_comm k x, M.add_assoc x k M.one]) y

private theorem mul_comm (x y : M.Num) : M.mul x y = M.mul y x :=
  M.eq_open_ind₂ (.mul (.var (.there .here)) (.var .here))
    (.mul (.var .here) (.var (.there .here))) x
    ((M.b5 x).trans (M.zero_mul x).symm)
    (fun k (ih : M.mul x k = M.mul k x) => by
      change M.mul x (M.add k M.one) = M.mul (M.add k M.one) x
      rw [M.b6, ih, M.succ_mul]) y

private theorem mono_right_of_le_succ (op : LFPNumTerm [.num, .num, .num] →
      LFPNumTerm [.num, .num, .num] → LFPNumTerm [.num, .num, .num])
    (f : M.Num → M.Num → M.Num)
    (hevalL : ∀ a b c : M.Num,
      (op (.var (.there .here)) (.var (.there (.there .here)))).eval M.toLFPInterp
        (ScopedEnv.cons c (ScopedEnv.cons a (ScopedEnv.cons b ScopedEnv.empty))) = f a b)
    (hevalR : ∀ a b c : M.Num,
      (op (.var (.there .here)) (.var .here)).eval M.toLFPInterp
        (ScopedEnv.cons c (ScopedEnv.cons a (ScopedEnv.cons b ScopedEnv.empty))) = f a c)
    (hstep : ∀ a k : M.Num, M.le (f a k) (f a (M.add k M.one)))
    (x : M.Num) {y₁ y₂ : M.Num} (h : M.le y₁ y₂) : M.le (f x y₁) (f x y₂) := by
  let vX : LFPNumTerm [.num, .num, .num] := .var (.there .here)
  let vY : LFPNumTerm [.num, .num, .num] := .var (.there (.there .here))
  let vZ : LFPNumTerm [.num, .num, .num] := .var .here
  let φ : OpenFormula [.num, .num, .num] := .imp (.leNum vY vZ) (.leNum (op vX vY) (op vX vZ))
  let ρ : Env M.Num M.Str [.num, .num] := ScopedEnv.cons x (ScopedEnv.cons y₁ ScopedEnv.empty)
  have hφ : ∀ z : M.Num, φ.Realize M.toLFPInterp (ScopedEnv.cons z ρ) ↔
      (M.le y₁ z → M.le (f x y₁) (f x z)) := fun z => by
    simp only [φ, vX, vY, vZ, ρ, OpenFormula.Realize, hevalL, hevalR]; rfl
  refine (hφ y₂).mp (M.open_ind φ ρ ?_ ?_ y₂) h
  · exact (hφ M.zero).mpr fun h0 => M.eq_zero_of_le_zero h0 ▸ M.le_refl _
  · intro k ih
    refine (hφ (M.add k M.one)).mpr fun hk1 => ?_
    by_cases heq : y₁ = M.add k M.one
    · exact heq ▸ M.le_refl _
    · exact M.le_trans (((hφ k).mp ih) ((M.b11 y₁ k).mpr ⟨hk1, heq⟩)) (hstep x k)

private theorem add_le_add {x₁ x₂ y₁ y₂ : M.Num} (hx : M.le x₁ x₂) (hy : M.le y₁ y₂) :
    M.le (M.add x₁ y₁) (M.add x₂ y₂) := by
  have hleft : ∀ (a b c : M.Num), M.le b c → M.le (M.add a b) (M.add a c) := fun a _ _ h =>
    M.mono_right_of_le_succ .add M.add (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun u k => (M.b4 u k).symm ▸ M.b8 (M.add u k) M.one) a h
  exact M.le_trans (hleft x₁ y₁ y₂ hy)
    (M.add_comm y₂ x₁ ▸ M.add_comm y₂ x₂ ▸ hleft y₂ x₁ x₂ hx)

private theorem mul_le_mul {x₁ x₂ y₁ y₂ : M.Num} (hx : M.le x₁ x₂) (hy : M.le y₁ y₂) :
    M.le (M.mul x₁ y₁) (M.mul x₂ y₂) := by
  have hleft : ∀ (a b c : M.Num), M.le b c → M.le (M.mul a b) (M.mul a c) := fun a _ _ h =>
    M.mono_right_of_le_succ .mul M.mul (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun u k => (M.b6 u k).symm ▸ M.b8 (M.mul u k) u) a h
  exact M.le_trans (hleft x₁ y₁ y₂ hy)
    (M.mul_comm y₂ x₁ ▸ M.mul_comm y₂ x₂ ▸ hleft y₂ x₁ x₂ hx)

private def EnvBoundedBy {Γ Δ : List Sort2} (ρ : Env M.Num M.Str Γ)
    (ρ' : Env M.Num M.Str Δ) (β : ScopedEnv (fun _ => L2NumTerm Γ) Δ) : Prop :=
  (∀ v : ScopedVar Δ .num, M.le (ρ' v) ((β v).eval M.toLFPInterp ρ)) ∧
    (∀ v : ScopedVar Δ .str, M.le (M.len (ρ' v)) ((β v).eval M.toLFPInterp ρ))

private theorem envBoundedBy_consNum {Γ Δ : List Sort2} {ρ : Env M.Num M.Str Γ}
    {ρ' : Env M.Num M.Str Δ} {β : ScopedEnv (fun _ => L2NumTerm Γ) Δ} {x : M.Num}
    {b : L2NumTerm Γ}
    (hx : M.le x (b.eval M.toLFPInterp ρ)) (hβ : M.EnvBoundedBy ρ ρ' β) :
    M.EnvBoundedBy ρ (ScopedEnv.cons x ρ' : Env M.Num M.Str (.num :: Δ)) (ScopedEnv.cons b β) :=
  ⟨fun v => by cases v with | here => exact hx | there w => exact hβ.1 w,
    fun v => by cases v with | there w => exact hβ.2 w⟩

private theorem eval_le_substBound {Γ Δ : List Sort2} {ρ : Env M.Num M.Str Γ}
    {ρ' : Env M.Num M.Str Δ} {β : ScopedEnv (fun _ => L2NumTerm Γ) Δ}
    (hβ : M.EnvBoundedBy ρ ρ' β) (t : L2NumTerm Δ) :
    M.le (t.eval M.toLFPInterp ρ') ((t.substBound β).eval M.toLFPInterp ρ) := by
  induction t with
  | var v => exact hβ.1 v
  | zero => exact M.le_refl M.zero
  | one => exact M.le_refl M.one
  | add _ _ iha ihb => exact M.add_le_add iha ihb
  | mul _ _ iha ihb => exact M.mul_le_mul iha ihb
  | len v => exact hβ.2 v

mutual

private theorem eval_le_boundAux {Γ : List Sort2} (t : LFPNumTerm Γ) (ρ : Env M.Num M.Str Γ) :
    M.le (t.eval M.toLFPInterp ρ) (t.bound.eval M.toLFPInterp ρ) := by
  match t with
  | .var _ | .zero | .one => exact M.le_refl _
  | .add a b => exact M.add_le_add (eval_le_boundAux a ρ) (eval_le_boundAux b ρ)
  | .mul a b => exact M.mul_le_mul (eval_le_boundAux a ρ) (eval_le_boundAux b ρ)
  | .pd a => exact M.le_trans (M.pd_le _) (eval_le_boundAux a ρ)
  | .len T => exact len_eval_le_lenBoundAux T ρ
  | .fSE X _ => exact M.le_trans (M.fSE_le _ _) (len_eval_le_lenBoundAux X ρ)
  | .minNum t₀ φ args =>
    exact M.le_trans (M.minNum_le t₀ φ _)
      (M.eval_le_substBound (termEnv_boundedBy args ρ) t₀)

private theorem len_eval_le_lenBoundAux {Γ : List Sort2} (T : LFPStrTerm Γ)
    (ρ : Env M.Num M.Str Γ) :
    M.le (M.len (T.eval M.toLFPInterp ρ)) (T.lenBound.eval M.toLFPInterp ρ) := by
  match T with
  | .svar _ => exact M.le_refl _
  | .compStr t₀ φ args =>
    exact M.le_trans (M.compStr_len_le t₀ φ _)
      (M.eval_le_substBound (termEnv_boundedBy args ρ) t₀)
  | .limRec G H t₀ y args =>
    simp only [LFPStrTerm.eval, LFPStrTerm.lenBound, L2NumTerm.eval]
    have hargs := termEnv_boundedBy args ρ
    by_cases hy0 : y.eval M.toLFPInterp ρ = M.zero
    · rw [hy0, M.limRec_zero]
      exact M.le_trans (len_eval_le_lenBoundAux G _)
        (M.le_trans (M.eval_le_substBound hargs G.lenBound) (M.b8 _ _))
    · have hk := M.b12'' (y.eval M.toLFPInterp ρ) hy0
      have hk_le : M.le (M.pd (y.eval M.toLFPInterp ρ)) (y.bound.eval M.toLFPInterp ρ) :=
        M.le_trans (M.pd_le _) (eval_le_boundAux y ρ)
      rw [← hk]
      refine M.le_trans (M.limRec_succ_len_le G H t₀ _ _) ?_
      refine M.le_trans (M.eval_le_substBound (M.envBoundedBy_consNum hk_le hargs) t₀) ?_
      rw [M.add_comm]
      exact M.b8 _ _

private theorem termEnv_boundedBy {Γ Δ : List Sort2} (σ : TermEnv Γ Δ)
    (ρ : Env M.Num M.Str Γ) : EnvBoundedBy M ρ (σ.eval M.toLFPInterp ρ) σ.bound := by
  match σ with
  | .nil => exact And.intro (fun v => nomatch v) (fun v => nomatch v)
  | .consNum a σ' =>
    exact M.envBoundedBy_consNum (eval_le_boundAux a ρ) (termEnv_boundedBy σ' ρ)
  | .consStr T σ' =>
    have ih := termEnv_boundedBy σ' ρ
    exact ⟨fun v => by cases v with | there w => exact ih.1 w,
      fun v => by
        cases v with
        | here => exact len_eval_le_lenBoundAux T ρ
        | there w => exact ih.2 w⟩

end

/-- Explicit polynomial-boundedness of `ℒ_FP` number terms: every `t : LFPNumTerm Γ` is bounded in
every `VPVModel` by the base `ℒ_A^2` term `t.bound` (Cook–Nguyen, §8.1). -/
theorem eval_le_bound {Γ : List Sort2} (t : LFPNumTerm Γ) (ρ : Env M.Num M.Str Γ) :
    M.le (t.eval M.toLFPInterp ρ) (t.bound.eval M.toLFPInterp ρ) :=
  M.eval_le_boundAux t ρ

/-- Explicit polynomial-boundedness of `ℒ_FP` string terms: the length `|T|` of every
`T : LFPStrTerm Γ` is bounded in every `VPVModel` by `T.lenBound : L2NumTerm Γ`
(Cook–Nguyen, §8.1). -/
theorem len_eval_le_lenBound {Γ : List Sort2} (T : LFPStrTerm Γ) (ρ : Env M.Num M.Str Γ) :
    M.le (M.len (T.eval M.toLFPInterp ρ)) (T.lenBound.eval M.toLFPInterp ρ) :=
  M.len_eval_le_lenBoundAux T ρ

/-! #### Open Elimination (Lemma 8.3) and `Σ₀ᴮ(ℒ_FP)` Schemes (Lemma 8.7) -/

private theorem minNumVal_eq_bound_iff {Δ : List Sort2} (t : L2NumTerm Δ)
    (φ : OpenFormula (.num :: Δ)) (ρ : Env M.Num M.Str Δ) :
    M.minNumVal t φ ρ = t.eval M.toLFPInterp ρ ↔
      ∀ z : M.Num, M.lt z (t.eval M.toLFPInterp ρ) →
        ¬ φ.Realize M.toLFPInterp (ScopedEnv.cons z ρ) := by
  refine ⟨fun heq z hz => M.minNum_minimal t φ ρ z (heq.symm ▸ hz), fun hall => ?_⟩
  refine M.b7 _ _ (M.minNum_le t φ ρ) (M.not_lt_iff_le.mp fun hlt => ?_)
  exact hall _ hlt (M.minNum_sat t φ ρ hlt)

/-- Eliminate a bounded quantifier over `u` via `minNum` bounded by `u.bound`. -/
private theorem minNum_guard_eq_bound_iff {Γ : List Sort2} (u : LFPNumTerm Γ)
    (ψ : OpenFormula (.num :: Γ)) (ρ : Env M.Num M.Str Γ) :
    M.minNumVal u.bound (.and (.not (.leNum (u.ren fun v => .there v) (.var .here))) ψ) ρ =
        u.bound.eval M.toLFPInterp ρ ↔
      ∀ z : M.Num, M.lt z (u.eval M.toLFPInterp ρ) →
        ¬ ψ.Realize M.toLFPInterp (ScopedEnv.cons z ρ) := by
  have hguard (z : M.Num) :
      let ρz : Env M.Num M.Str (.num :: Γ) := ScopedEnv.cons z ρ
      ¬ M.le ((u.ren fun v => .there v).eval M.toLFPInterp ρz) z ↔
        M.lt z (u.eval M.toLFPInterp ρ) := by
    intro ρz
    rw [u.eval_ren]
    have hpull : envPull (fun v => .there v) ρz = ρ := by ext s v; rfl
    rw [hpull]
    exact M.not_le_iff_lt
  exact (M.minNumVal_eq_bound_iff u.bound _ ρ).trans
    ⟨fun h z hzu hψ =>
      h z (M.lt_of_lt_of_le hzu (M.eval_le_bound u ρ)) ⟨(hguard z).mpr hzu, hψ⟩,
      fun h z _ ⟨hg, hψ⟩ => h z ((hguard z).mp hg) hψ⟩

/-- Quantifier elimination for `Σ₀ᴮ(ℒ_FP)` in `VPV` (Cook–Nguyen, §8.1 Lemma 8.3): every
`Σ₀ᴮ(ℒ_FP)` formula `φ` is equivalent in every `VPVModel` to the open `ℒ_FP`-formula `φ.toOpen`. -/
theorem realize_toOpen {Γ : List Sort2} (φ : Sigma0BFormula Γ) (ρ : Env M.Num M.Str Γ) :
    φ.toOpen.Realize M.toLFPInterp ρ ↔ φ.Realize M.toLFPInterp ρ := by
  induction φ with
  | eqNum _ _ | eqStr _ _ | leNum _ _ | bit _ _ => rfl
  | not _ ih => simp only [Sigma0BFormula.toOpen, OpenFormula.Realize, Sigma0BFormula.Realize, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [Sigma0BFormula.toOpen, OpenFormula.Realize, Sigma0BFormula.Realize, ih₁, ih₂]
  | bAll u ψ ih =>
    simp only [Sigma0BFormula.toOpen, OpenFormula.Realize, LFPNumTerm.eval,
      TermEnv.eval_id, L2NumTerm.eval_toLFP, Sigma0BFormula.Realize,
      M.minNum_guard_eq_bound_iff]
    exact forall_congr' fun z => imp_congr_right fun _ => Classical.not_not.trans (ih _)
  | bEx u ψ ih =>
    simp only [Sigma0BFormula.toOpen, OpenFormula.Realize, LFPNumTerm.eval,
      TermEnv.eval_id, L2NumTerm.eval_toLFP, Sigma0BFormula.Realize,
      M.minNum_guard_eq_bound_iff, not_forall, exists_prop]
    exact exists_congr fun z => and_congr_right fun _ => Classical.not_not.trans (ih _)

/-- `Σ₀ᴮ(ℒ_FP)-COMP` holds in every `VPVModel` (Cook–Nguyen, §5.1 Definition 5.2 and §8.1
Lemma 8.7): for every `Σ₀ᴮ(ℒ_FP)` formula `φ(z, ρ)` and number `y`, there exists a string `Z`
with `|Z| ≤ y` whose bits below `y` agree with `φ`. -/
theorem sigma0B_comp {Δ : List Sort2} (φ : Sigma0BFormula (.num :: Δ))
    (ρ : Env M.Num M.Str Δ) (y : M.Num) :
    ∃ Z : M.Str, M.le (M.len Z) y ∧
      ∀ z : M.Num, M.lt z y →
        (M.bit Z z ↔ φ.Realize M.toLFPInterp (ScopedEnv.cons z ρ)) := by
  refine ⟨M.compStrVal (.var .here) (φ.toOpen.ren renSkip) (ScopedEnv.cons y ρ),
    M.compStr_len_le _ _ _, fun z hz => ?_⟩
  rw [M.compStr_bit]
  exact (and_iff_right hz).trans
    ((φ.toOpen.realize_renSkip M.toLFPInterp z y ρ).trans (M.realize_toOpen φ _))

/-- `Σ₀ᴮ(ℒ_FP)-IND` holds in every `VPVModel` (Cook–Nguyen, §5.1 Definition 5.4 and §8.1
Lemma 8.7). -/
theorem sigma0B_ind {Δ : List Sort2} (φ : Sigma0BFormula (.num :: Δ))
    (ρ : Env M.Num M.Str Δ)
    (h0 : φ.Realize M.toLFPInterp (ScopedEnv.cons M.zero ρ))
    (hstep : ∀ x : M.Num, φ.Realize M.toLFPInterp (ScopedEnv.cons x ρ) →
      φ.Realize M.toLFPInterp (ScopedEnv.cons (M.add x M.one) ρ)) :
    ∀ y : M.Num, φ.Realize M.toLFPInterp (ScopedEnv.cons y ρ) := fun y =>
  (M.realize_toOpen φ _).mp <| M.open_ind φ.toOpen ρ ((M.realize_toOpen φ _).mpr h0)
    (fun x hx => (M.realize_toOpen φ _).mpr (hstep x ((M.realize_toOpen φ _).mp hx))) y

/-- `Σ₀ᴮ(ℒ_FP)-MIN` holds in every `VPVModel` (Cook–Nguyen, §5.1 Definition 5.5 and §8.1
Lemma 8.7). -/
theorem sigma0B_min {Δ : List Sort2} (φ : Sigma0BFormula (.num :: Δ))
    (ρ : Env M.Num M.Str Δ) {y : M.Num}
    (hy : φ.Realize M.toLFPInterp (ScopedEnv.cons y ρ)) :
    ∃ x : M.Num, M.le x y ∧ φ.Realize M.toLFPInterp (ScopedEnv.cons x ρ) ∧
      ∀ z : M.Num, M.lt z x → ¬ φ.Realize M.toLFPInterp (ScopedEnv.cons z ρ) := by
  obtain ⟨x, hxy, hx, hmin⟩ := M.open_min φ.toOpen ρ ((M.realize_toOpen φ _).mpr hy)
  exact ⟨x, hxy, (M.realize_toOpen φ _).mp hx,
    fun z hz => (hmin z hz) ∘ (M.realize_toOpen φ _).mpr⟩

end VPVModel

/-! ### 4. Standard Model `(ℕ, ℕ)` of `VPV` -/

open Classical in
/-- Encode the prefix `{z < n | P z}` as a natural number via bitwise OR of powers of two. -/
private noncomputable def natCompStr (n : ℕ) (P : ℕ → Prop) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => if P k then natCompStr k P ||| 2 ^ k else natCompStr k P

private theorem natCompStr_testBit (n : ℕ) (P : ℕ → Prop) (z : ℕ) :
    (natCompStr n P).testBit z = true ↔ z < n ∧ P z := by
  classical
  induction n with
  | zero => simp [natCompStr]
  | succ k ih =>
    simp only [natCompStr]
    split_ifs with hPk
    · simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ih, decide_eq_true_eq]
      exact ⟨fun h => h.elim (fun ⟨_, hPz⟩ => ⟨by omega, hPz⟩) fun hk => ⟨by omega, hk ▸ hPk⟩,
        fun ⟨_, hPz⟩ => if hzk : k = z then Or.inr hzk else Or.inl ⟨by omega, hPz⟩⟩
    · simp only [ih]
      exact ⟨fun ⟨_, hPz⟩ => ⟨by omega, hPz⟩,
        fun ⟨_, hPz⟩ => ⟨Nat.lt_of_le_of_ne (by omega) fun hk => hPk (hk ▸ hPz), hPz⟩⟩

open Classical in
/-- Least `z < n` satisfying `P`, or `n` if none exists. -/
private noncomputable def natMinNum (n : ℕ) (P : ℕ → Prop) : ℕ :=
  if h : ∃ z < n, P z then Nat.find h else n

private theorem natMinNum_le (n : ℕ) (P : ℕ → Prop) : natMinNum n P ≤ n := by
  classical
  unfold natMinNum
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

private theorem natMinNum_sat {n : ℕ} {P : ℕ → Prop} (hlt : natMinNum n P < n) :
    P (natMinNum n P) := by
  classical
  unfold natMinNum at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · exact absurd hlt (Nat.lt_irrefl n)

private theorem natMinNum_minimal {n : ℕ} {P : ℕ → Prop} {z : ℕ}
    (hlt : z < natMinNum n P) : ¬ P z := by
  classical
  unfold natMinNum at hlt
  split_ifs at hlt with h
  · exact fun hPz => Nat.find_min h hlt ⟨lt_trans hlt (Nat.find_spec h).1, hPz⟩
  · exact fun hPz => h ⟨z, hlt, hPz⟩

private theorem testBit_eq_false_of_size_le {X i : ℕ} (hi : X.size ≤ i) :
    X.testBit i = false :=
  Nat.testBit_lt_two_pow
    (lt_of_lt_of_le (Nat.lt_size_self X) (Nat.pow_le_pow_right (by omega) hi))

private noncomputable def natFSE (X Y : ℕ) : ℕ :=
  natMinNum X.size fun z => X.testBit z ≠ Y.testBit z

private def stdL2Eval {Γ : List Sort2} : L2NumTerm Γ → Env ℕ ℕ Γ → ℕ
  | .var v, ρ => ρ v
  | .zero, _ => 0
  | .one, _ => 1
  | .add a b, ρ => stdL2Eval a ρ + stdL2Eval b ρ
  | .mul a b, ρ => stdL2Eval a ρ * stdL2Eval b ρ
  | .len v, ρ => (ρ v).size

mutual

private noncomputable def stdNumEval {Γ : List Sort2} : LFPNumTerm Γ → Env ℕ ℕ Γ → ℕ
  | .var v, ρ => ρ v
  | .zero, _ => 0
  | .one, _ => 1
  | .add a b, ρ => stdNumEval a ρ + stdNumEval b ρ
  | .mul a b, ρ => stdNumEval a ρ * stdNumEval b ρ
  | .pd a, ρ => stdNumEval a ρ - 1
  | .len T, ρ => (stdStrEval T ρ).size
  | .fSE X Y, ρ => natFSE (stdStrEval X ρ) (stdStrEval Y ρ)
  | .minNum t φ args, ρ =>
    let ρ' := stdEnvEval args ρ
    natMinNum (stdL2Eval t ρ') fun z => stdOpenRealize φ (ScopedEnv.cons z ρ')

private noncomputable def stdStrEval {Γ : List Sort2} : LFPStrTerm Γ → Env ℕ ℕ Γ → ℕ
  | .svar v, ρ => ρ v
  | .compStr t φ args, ρ =>
    let ρ' := stdEnvEval args ρ
    natCompStr (stdL2Eval t ρ') fun z => stdOpenRealize φ (ScopedEnv.cons z ρ')
  | .limRec G H t y args, ρ =>
    let ρ' := stdEnvEval args ρ
    Nat.rec (stdStrEval G ρ') (fun k prev =>
      let next := stdStrEval H (ScopedEnv.cons k (ScopedEnv.cons prev ρ'))
      natCompStr (stdL2Eval t (ScopedEnv.cons k ρ')) fun z => next.testBit z = true)
      (stdNumEval y ρ)

private noncomputable def stdOpenRealize {Γ : List Sort2} : OpenFormula Γ → Env ℕ ℕ Γ → Prop
  | .eqNum a b, ρ => stdNumEval a ρ = stdNumEval b ρ
  | .eqStr T U, ρ => stdStrEval T ρ = stdStrEval U ρ
  | .leNum a b, ρ => stdNumEval a ρ ≤ stdNumEval b ρ
  | .bit T a, ρ => (stdStrEval T ρ).testBit (stdNumEval a ρ) = true
  | .not φ, ρ => ¬ stdOpenRealize φ ρ
  | .and φ ψ, ρ => stdOpenRealize φ ρ ∧ stdOpenRealize ψ ρ
  | .or φ ψ, ρ => stdOpenRealize φ ρ ∨ stdOpenRealize ψ ρ
  | .imp φ ψ, ρ => stdOpenRealize φ ρ → stdOpenRealize ψ ρ

private noncomputable def stdEnvEval {Γ : List Sort2} :
    {Δ : List Sort2} → TermEnv Γ Δ → Env ℕ ℕ Γ → Env ℕ ℕ Δ
  | [], .nil, _ => ScopedEnv.empty
  | .num :: _, .consNum t σ, ρ => ScopedEnv.cons (stdNumEval t ρ) (stdEnvEval σ ρ)
  | .str :: _, .consStr T σ, ρ => ScopedEnv.cons (stdStrEval T ρ) (stdEnvEval σ ρ)

end

private noncomputable abbrev stdLFPInterp : LFPInterp.{0} where
  Num := ℕ
  Str := ℕ
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  pd := (· - 1)
  le := (· ≤ ·)
  len := Nat.size
  fSE := natFSE
  bit := fun X y => X.testBit y = true
  compStrVal t φ ρ := natCompStr (stdL2Eval t ρ) fun z => stdOpenRealize φ (ScopedEnv.cons z ρ)
  minNumVal t φ ρ := natMinNum (stdL2Eval t ρ) fun z => stdOpenRealize φ (ScopedEnv.cons z ρ)
  limRecVal := fun G H t y ρ =>
    Nat.rec (stdStrEval G ρ) (fun k prev =>
      let next := stdStrEval H (ScopedEnv.cons k (ScopedEnv.cons prev ρ))
      natCompStr (stdL2Eval t (ScopedEnv.cons k ρ)) fun z => next.testBit z = true) y

private theorem stdLFPInterp_lt_iff (x y : ℕ) : stdLFPInterp.lt x y ↔ x < y := by
  change (x ≤ y ∧ x ≠ y) ↔ x < y; omega

private theorem stdL2Eval_eq {Γ : List Sort2} (t : L2NumTerm Γ) (ρ : Env ℕ ℕ Γ) :
    t.eval stdLFPInterp ρ = stdL2Eval t ρ := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add a b iha ihb =>
    change a.eval stdLFPInterp ρ + b.eval stdLFPInterp ρ = stdL2Eval a ρ + stdL2Eval b ρ
    rw [iha, ihb]
  | mul a b iha ihb =>
    change a.eval stdLFPInterp ρ * b.eval stdLFPInterp ρ = stdL2Eval a ρ * stdL2Eval b ρ
    rw [iha, ihb]

mutual

private theorem stdNumEval_eq {Γ : List Sort2} (t : LFPNumTerm Γ) (ρ : Env ℕ ℕ Γ) :
    t.eval stdLFPInterp ρ = stdNumEval t ρ := by
  match t with
  | .var _ | .zero | .one => rfl
  | .add a b => simp only [LFPNumTerm.eval, stdNumEval, stdNumEval_eq a ρ, stdNumEval_eq b ρ]
  | .mul a b => simp only [LFPNumTerm.eval, stdNumEval, stdNumEval_eq a ρ, stdNumEval_eq b ρ]
  | .pd a => simp only [LFPNumTerm.eval, stdNumEval, stdNumEval_eq a ρ]
  | .len T => simp only [LFPNumTerm.eval, stdNumEval, stdStrEval_eq T ρ]
  | .fSE X Y => simp only [LFPNumTerm.eval, stdNumEval, stdStrEval_eq X ρ, stdStrEval_eq Y ρ]
  | .minNum _ _ args => simp only [LFPNumTerm.eval, stdNumEval, stdEnvEval_eq args ρ]

private theorem stdStrEval_eq {Γ : List Sort2} (T : LFPStrTerm Γ) (ρ : Env ℕ ℕ Γ) :
    T.eval stdLFPInterp ρ = stdStrEval T ρ := by
  match T with
  | .svar _ => rfl
  | .compStr _ _ args => simp only [LFPStrTerm.eval, stdStrEval, stdEnvEval_eq args ρ]
  | .limRec _ _ _ y args =>
    simp only [LFPStrTerm.eval, stdStrEval, stdNumEval_eq y ρ, stdEnvEval_eq args ρ]

private theorem stdEnvEval_eq {Γ Δ : List Sort2} (σ : TermEnv Γ Δ) (ρ : Env ℕ ℕ Γ) :
    σ.eval stdLFPInterp ρ = stdEnvEval σ ρ := by
  match σ with
  | .nil => rfl
  | .consNum t σ' =>
    simp only [TermEnv.eval, stdEnvEval, stdNumEval_eq t ρ, stdEnvEval_eq σ' ρ]
  | .consStr T σ' =>
    simp only [TermEnv.eval, stdEnvEval, stdStrEval_eq T ρ, stdEnvEval_eq σ' ρ]

end

private theorem stdOpenRealize_eq {Γ : List Sort2} (φ : OpenFormula Γ) (ρ : Env ℕ ℕ Γ) :
    φ.Realize stdLFPInterp ρ ↔ stdOpenRealize φ ρ := by
  match φ with
  | .eqNum a b | .leNum a b =>
    simp only [OpenFormula.Realize, stdOpenRealize, stdNumEval_eq a ρ, stdNumEval_eq b ρ]
  | .eqStr T U =>
    simp only [OpenFormula.Realize, stdOpenRealize, stdStrEval_eq T ρ, stdStrEval_eq U ρ]
  | .bit T a =>
    simp only [OpenFormula.Realize, stdOpenRealize, stdStrEval_eq T ρ, stdNumEval_eq a ρ]
  | .not ψ => simp only [OpenFormula.Realize, stdOpenRealize, stdOpenRealize_eq ψ ρ]
  | .and ψ χ | .or ψ χ | .imp ψ χ =>
    simp only [OpenFormula.Realize, stdOpenRealize, stdOpenRealize_eq ψ ρ, stdOpenRealize_eq χ ρ]

private noncomputable def stdVPVModelAux : VPVModel.{0} where
  toLFPInterp := stdLFPInterp
  b1 := fun (x : ℕ) => Nat.succ_ne_zero x
  b2 := fun (_ _ : ℕ) => Nat.succ.inj
  b3 := Nat.add_zero
  b4 := fun (x y : ℕ) => (Nat.add_assoc x y 1).symm
  b5 := Nat.mul_zero
  b6 := Nat.mul_succ
  b7 := fun (_ _ : ℕ) => Nat.le_antisymm
  b8 := Nat.le_add_right
  b9 := Nat.zero_le
  b10 := Nat.le_total
  b11 := fun (x y : ℕ) => by rw [stdLFPInterp_lt_iff]; exact Nat.lt_succ_iff.symm
  b12' := rfl
  b12'' := fun (x : ℕ) hx => Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)
  l1 := fun (X y : ℕ) hb => by
    rw [stdLFPInterp_lt_iff]
    by_contra hnot
    exact Bool.false_ne_true ((testBit_eq_false_of_size_le (Nat.le_of_not_lt hnot)).symm.trans hb)
  l2 := fun (X y : ℕ) (hy : y + 1 = X.size) => by
    have hge : 2 ^ y ≤ X := Nat.not_lt.mp (mt Nat.size_le.mpr (by omega))
    have hlt : X < 2 ^ (y + 1) := hy.symm ▸ Nat.lt_size_self X
    have h1 : 1 ≤ X / 2 ^ y := Nat.div_pos hge (Nat.two_pow_pos y)
    have h2 : X / 2 ^ y < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos y)).mpr
      (by simpa [Nat.pow_succ, Nat.mul_comm] using hlt)
    have hdiv : X / 2 ^ y = 1 := by omega
    change X.testBit y = true
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  fSE_le := fun (X Y : ℕ) => natMinNum_le X.size _
  fSE_diff := fun (X Y : ℕ) hlt => by
    have hne : X.testBit (natFSE X Y) ≠ Y.testBit (natFSE X Y) :=
      natMinNum_sat ((stdLFPInterp_lt_iff _ _).mp hlt)
    change ¬ (X.testBit (natFSE X Y) = true ↔ Y.testBit (natFSE X Y) = true)
    cases hX : X.testBit (natFSE X Y) <;> cases hY : Y.testBit (natFSE X Y) <;> simp_all
  fSE_minimal := fun (X Y z : ℕ) hlt => by
    have heq : X.testBit z = Y.testBit z :=
      Classical.not_not.mp (natMinNum_minimal ((stdLFPInterp_lt_iff _ _).mp hlt))
    change X.testBit z = true ↔ Y.testBit z = true
    rw [heq]
  se' := fun (X Y : ℕ) (hlen : X.size = Y.size) (hf : natFSE X Y = X.size) => by
    apply Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < X.size
    · exact Classical.not_not.mp (natMinNum_minimal (hf.symm ▸ hi))
    · rw [testBit_eq_false_of_size_le (Nat.le_of_not_lt hi),
        testBit_eq_false_of_size_le (hlen ▸ Nat.le_of_not_lt hi)]
  compStr_bit := fun t φ ρ z => by
    change (natCompStr (stdL2Eval t ρ) _).testBit z = true ↔ _
    rw [natCompStr_testBit, stdLFPInterp_lt_iff, stdL2Eval_eq, stdOpenRealize_eq]
  minNum_le := fun t _ ρ => by
    change natMinNum (stdL2Eval t ρ) _ ≤ t.eval stdLFPInterp ρ
    rw [stdL2Eval_eq]; exact natMinNum_le _ _
  minNum_sat := fun t φ ρ hlt => by
    rw [stdLFPInterp_lt_iff, stdL2Eval_eq] at hlt
    exact (stdOpenRealize_eq φ _).mpr (natMinNum_sat hlt)
  minNum_minimal := fun _ φ _ _ hlt =>
    (natMinNum_minimal ((stdLFPInterp_lt_iff _ _).mp hlt)) ∘ (stdOpenRealize_eq φ _).mp
  limRec_zero := fun G _ _ ρ => (stdStrEval_eq G ρ).symm
  limRec_succ := fun _ H t k ρ z => by
    change (natCompStr (stdL2Eval t (ScopedEnv.cons k ρ)) _).testBit z = true ↔ _
    rw [natCompStr_testBit, stdLFPInterp_lt_iff, stdL2Eval_eq, stdStrEval_eq]


/-- The standard two-sorted model `(ℕ, ℕ)` of `VPV` (with finite binary strings represented as
natural numbers via `Nat.testBit` and length `Nat.size`), witnessing consistency of `VPVModel`
([CookNguyen2010], §5.1 and §8.1). Its carriers `(ℕ, ℕ)` and base operations (`0`, `1`, `+`, `*`,
`· - 1`, `≤`, `Nat.size`, and `fun X y => X.testBit y = true`) reduce definitionally across
`module` imports, while `fSE`, `compStrVal`, `minNumVal`, and `limRecVal` are governed by the
`VPVModel` axioms. -/
@[expose] noncomputable def standardVPVModel : VPVModel.{0} :=
  let h : ∃ ops : (ℕ → ℕ → ℕ) ×
      (∀ {Δ : List Sort2}, L2NumTerm Δ → OpenFormula (.num :: Δ) → Env ℕ ℕ Δ → ℕ) ×
      (∀ {Δ : List Sort2}, L2NumTerm Δ → OpenFormula (.num :: Δ) → Env ℕ ℕ Δ → ℕ) ×
      (∀ {Δ : List Sort2}, LFPStrTerm Δ → LFPStrTerm (.num :: .str :: Δ) →
        L2NumTerm (.num :: Δ) → ℕ → Env ℕ ℕ Δ → ℕ),
      Nonempty { M : VPVModel.{0} //
        M.toLFPInterp =
          { Num := ℕ, Str := ℕ, zero := 0, one := 1, add := (· + ·), mul := (· * ·),
            pd := (· - 1), le := (· ≤ ·), len := Nat.size,
            fSE := fun X Y => ops.fst X Y,
            bit := fun X y => X.testBit y = true,
            compStrVal := fun t φ ρ => match ops with | (_, c, _, _) => c t φ ρ,
            minNumVal := fun t φ ρ => match ops with | (_, _, m, _) => m t φ ρ,
            limRecVal := fun G H t y ρ => match ops with | (_, _, _, r) => r G H t y ρ } } := by
    exact ⟨(natFSE, @stdLFPInterp.compStrVal, @stdLFPInterp.minNumVal, @stdLFPInterp.limRecVal),
      ⟨⟨stdVPVModelAux, rfl⟩⟩⟩
  { Num := ℕ
    Str := ℕ
    zero := 0
    one := 1
    add := (· + ·)
    mul := (· * ·)
    pd := (· - 1)
    le := (· ≤ ·)
    len := Nat.size
    fSE := fun X Y => h.choose.fst X Y
    bit := fun X y => X.testBit y = true
    compStrVal := fun t φ ρ => match h.choose with | (_, c, _, _) => c t φ ρ
    minNumVal := fun t φ ρ => match h.choose with | (_, _, m, _) => m t φ ρ
    limRecVal := fun G H t y ρ => match h.choose with | (_, _, _, r) => r G H t y ρ
    b1 := by exact stdVPVModelAux.b1
    b2 := by exact stdVPVModelAux.b2
    b3 := by exact stdVPVModelAux.b3
    b4 := by exact stdVPVModelAux.b4
    b5 := by exact stdVPVModelAux.b5
    b6 := by exact stdVPVModelAux.b6
    b7 := by exact stdVPVModelAux.b7
    b8 := by exact stdVPVModelAux.b8
    b9 := by exact stdVPVModelAux.b9
    b10 := by exact stdVPVModelAux.b10
    b11 := by exact stdVPVModelAux.b11
    b12' := by exact stdVPVModelAux.b12'
    b12'' := by exact stdVPVModelAux.b12''
    l1 := by exact stdVPVModelAux.l1
    l2 := by exact stdVPVModelAux.l2
    fSE_le := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    fSE_diff := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    fSE_minimal := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    se' := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    compStr_bit := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    minNum_le := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    minNum_sat := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    minNum_minimal := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    limRec_zero := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption
    limRec_succ := by obtain ⟨⟨M, hM⟩⟩ := h.choose_spec; cases M; cases hM; assumption }

/-- `VPVModel` is consistent (non-empty), witnessed by `standardVPVModel`. -/
noncomputable instance : Nonempty VPVModel.{0} := ⟨standardVPVModel⟩

end Cslib.Logic.BoundedArithmetic
