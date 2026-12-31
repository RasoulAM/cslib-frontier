/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.VPV
import Mathlib.Data.Nat.Bitwise

/-!
# Two-Sorted Bounded Formulas and Model Structures (`2-BASIC`, `V^i`)

This module formalizes the base two-sorted arithmetic language `ℒ_A^2`, the generalized bounded
formula hierarchy (`Σ₀ᴮ`, `Σᵢᴮ`, `Πᵢᴮ`), named-field model structures for `2-BASIC` and `V^i`,
the forgetful embeddings `VPVModel.toTwoBasicModel` and `VPVModel.toV0Model`, core order,
commutative semiring, comprehension, induction, maximization, minimization, and binary
string-order bootstrapping inside every `TwoBasicModel` and `ViModel`, and standard `(ℕ, ℕ)`
consistency models `standardTwoBasicModel` and `standardViModel`.

All theorem, corollary, and definition locators for `[CookNguyen2010]` follow the September 3,
2008 author draft numbering (verified against `manual/sources/bounded-arithmetic.md`).

## Main definitions

* `Cslib.Logic.BoundedArithmetic.L2Interp`, `LFPInterp.toL2Interp`, `L2Interp.lt`,
  `L2Interp.strLt`, `L2Interp.strLe`, `L2Interp.IsStrSucc`: base `ℒ_A^2` interpretations and
  binary string order/successor relations ([CookNguyen2010], §4B, §8C Definition 8.39).
* `Cslib.Logic.BoundedArithmetic.BoundedFormula2`, `BoundedFormula2.Realize`,
  `BoundedFormula2.IsSigma0B`, `BoundedFormula2.IsSigmaB`, `BoundedFormula2.IsPiB`,
  `BoundedFormula2.toSigma0B`: two-sorted bounded formulas, generalized quantifier-alternation
  hierarchy (`gΣᵢᴮ`/`gΠᵢᴮ`, [CookNguyen2010], §4B-§4C Definition 4.14 and §6B Definition 6.17),
  and embedding of `Σ₀ᴮ` into `Sigma0BFormula`.
* `Cslib.Logic.BoundedArithmetic.TwoBasicModel`, `ViModel`, `V0Model`: named-field models for
  `2-BASIC` and `V^i = 2-BASIC + Σᵢᴮ-COMP` ([CookNguyen2010], §5A Definitions 5.2-5.3).
* `Cslib.Logic.BoundedArithmetic.VPVModel.toTwoBasicModel`, `VPVModel.toV0Model`: canonical
  embeddings of every `VPVModel` into `TwoBasicModel` and `V0Model` (`V^0 ≤ VPV`).
* `Cslib.Logic.BoundedArithmetic.ViModel.strLt2`, `ViModel.strLe2`: `Σ₀ᴮ` defining formulas for
  the binary string order in any `V^i` model ([CookNguyen2010], §8C Definition 8.39).
* `Cslib.Logic.BoundedArithmetic.standardTwoBasicModel`, `standardViModel`: exposed standard
  `(ℕ, ℕ)` model witnesses for `2-BASIC` and every `V^i`.

## Main results

* `Cslib.Logic.BoundedArithmetic.BoundedFormula2.hasRank_mono_succ`, `IsSigmaB.mono`,
  `IsPiB.toSigmaB_succ`: hierarchy monotonicity `Σᵢᴮ ⊆ Σⱼᴮ` and `Πᵢᴮ ⊆ Σᵢ₊₁ᴮ`.
* `Cslib.Logic.BoundedArithmetic.ViModel.piIB_comp`, `ViModel.sigmaIB_ind`, `ViModel.piIB_ind`,
  `ViModel.sigmaIB_max`, `ViModel.sigmaIB_min`: comprehension, induction, maximization, and
  minimization in every `V^i` model ([CookNguyen2010], §5A Corollary 5.8, §6A Corollary 6.1).
* `Cslib.Logic.BoundedArithmetic.ViModel.add_comm`, `ViModel.add_assoc`, `ViModel.mul_comm`,
  `ViModel.mul_assoc`, `ViModel.left_distrib`, `ViModel.add_le_add`, `ViModel.mul_le_mul`,
  `ViModel.add_left_cancel`: commutative semiring, order, and cancellation laws in every `V^i`.
* `Cslib.Logic.BoundedArithmetic.ViModel.strLt_trichotomy`, `ViModel.strLe_total`,
  `ViModel.realize_strLt2`, `ViModel.realize_strLe2`: totality and `Σ₀ᴮ`-definability of binary
  string order in `V^i` ([CookNguyen2010], §8C Exercise 8.40).

## References

* [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010] (September 3,
  2008 author draft numbering).
* Edward Lockhart, `https://github.com/cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
  `cc40325c6eb885d36fc476337a7fc609326ccc66`, Apache-2.0): base `VPV` syntax, semantics,
  `VPVModel`, and `standardVPVModel`; base order and semiring proofs (`le_refl`, `lt_succ_self`,
  `not_lt_of_le`, `not_le_of_lt`, `not_le_iff_lt`, `not_lt_iff_le`, `eq_zero_of_le_zero`,
  `succ_le_of_lt`, `lt_of_lt_of_le`, `zero_add`, `succ_add`, `add_comm`, `add_assoc`, `zero_mul`,
  `succ_mul`, `mul_comm`) adapted from `VPV.lean`'s private helpers to arbitrary `TwoBasicModel`
  and `ViModel` structures.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

universe u

/-! ### 1. Environment Lookup Lemmas -/

/-- Looking up `.here` in a number-extended two-sorted environment returns the prepended number.
Specialized beyond `ScopedEnv.cons_here` because `SortCarrier` is a `def` rather than an `abbrev`,
so `simp` does not unify `M.Num` against `SortCarrier M.Num M.Str .num` in its key tree. -/
@[simp, scoped grind =]
theorem env_cons_num_here {N S : Type u} {Γ : List Sort2} (x : N) (ρ : Env N S Γ) :
    (ScopedEnv.cons (D := SortCarrier N S) (i := .num) x ρ) .here = x := rfl

/-- Looking up `.here` in a string-extended two-sorted environment returns the prepended string.
Specialized beyond `ScopedEnv.cons_here` because `SortCarrier` is `def`, not `abbrev`. -/
@[simp, scoped grind =]
theorem env_cons_str_here {N S : Type u} {Γ : List Sort2} (X : S) (ρ : Env N S Γ) :
    (ScopedEnv.cons (D := SortCarrier N S) (i := .str) X ρ) .here = X := rfl

/-- Looking up `.there v` in a number-extended two-sorted environment delegates to the tail.
Specialized beyond `ScopedEnv.cons_there` because `SortCarrier` is `def`, not `abbrev`. -/
@[simp, scoped grind =]
theorem env_cons_num_there {N S : Type u} {Γ : List Sort2} {s : Sort2} (x : N) (ρ : Env N S Γ)
    (v : ScopedVar Γ s) :
    (ScopedEnv.cons (D := SortCarrier N S) (i := .num) x ρ) (.there v) = ρ v := rfl

/-- Looking up `.there v` in a string-extended two-sorted environment delegates to the tail.
Specialized beyond `ScopedEnv.cons_there` because `SortCarrier` is `def`, not `abbrev`. -/
@[simp, scoped grind =]
theorem env_cons_str_there {N S : Type u} {Γ : List Sort2} {s : Sort2} (X : S) (ρ : Env N S Γ)
    (v : ScopedVar Γ s) :
    (ScopedEnv.cons (D := SortCarrier N S) (i := .str) X ρ) (.there v) = ρ v := rfl

/-! ### 2. Base Two-Sorted Language `ℒ_A^2`, Bounded Formulas, and Hierarchy Classes -/

/-- Interpretation of the base two-sorted arithmetic language `ℒ_A^2 = [0, 1, +, ·, |·|; ≤, ∈]`
([CookNguyen2010], §4B). -/
structure L2Interp where
  /-- Carrier of the number sort. -/
  Num : Type u
  /-- Carrier of the finite binary string sort. -/
  Str : Type u
  /-- Zero constant `0`. -/
  zero : Num
  /-- One constant `1`. -/
  one : Num
  /-- Addition on numbers. -/
  add : Num → Num → Num
  /-- Multiplication on numbers. -/
  mul : Num → Num → Num
  /-- Order relation `≤` on numbers. -/
  le : Num → Num → Prop
  /-- Length function `|X|` on strings. -/
  len : Str → Num
  /-- Bit membership relation `X(z)`. -/
  bit : Str → Num → Prop

/-- Forgetful projection from an `ℒ_FP`-interpretation to its underlying `ℒ_A^2`-interpretation. -/
abbrev LFPInterp.toL2Interp (I : LFPInterp.{u}) : L2Interp.{u} where
  Num := I.Num
  Str := I.Str
  zero := I.zero
  one := I.one
  add := I.add
  mul := I.mul
  le := I.le
  len := I.len
  bit := I.bit

namespace L2Interp

variable (I : L2Interp.{u})

/-- Strict number order `x < y := x ≤ y ∧ x ≠ y`. -/
@[expose] def lt (x y : I.Num) : Prop := I.le x y ∧ x ≠ y

/-- Strict binary value order `X < Y` on `I.Str` ([CookNguyen2010], §8C Definition 8.39). -/
@[expose] def strLt (X Y : I.Str) : Prop :=
  ∃ m : I.Num, ¬ I.bit X m ∧ I.bit Y m ∧ ∀ j : I.Num, I.lt m j → (I.bit X j ↔ I.bit Y j)

/-- Weak binary value order `X ≤ Y` on `I.Str` ([CookNguyen2010], §8C Definition 8.39). -/
@[expose] def strLe (X Y : I.Str) : Prop := X = Y ∨ I.strLt X Y

/-- Immediate binary string successor relation `IsStrSucc X Y` ([CookNguyen2010], §8C). -/
@[expose] def IsStrSucc (X Y : I.Str) : Prop := I.strLt X Y ∧ ∀ Z : I.Str, I.strLt X Z → I.strLe Y Z

/-- Irreflexivity of `<`. -/
@[simp] theorem lt_irrefl (x : I.Num) : ¬ I.lt x x := fun h => h.2 rfl

/-- Irreflexivity of `strLt`. -/
@[simp] theorem strLt_irrefl (X : I.Str) : ¬ I.strLt X X := fun ⟨_, hnx, hx, _⟩ => hnx hx

/-- Reflexivity of `strLe`. -/
@[simp] theorem strLe_refl (X : I.Str) : I.strLe X X := Or.inl rfl

/-- `strLt X Y ↔ strLe X Y ∧ X ≠ Y`. -/
theorem strLt_iff_strLe_and_ne {X Y : I.Str} : I.strLt X Y ↔ I.strLe X Y ∧ X ≠ Y :=
  ⟨fun h => ⟨Or.inr h, fun heq => I.strLt_irrefl X (heq ▸ h)⟩,
    fun ⟨hle, hne⟩ => hle.resolve_left hne⟩

end L2Interp

/-- Rename free variables in a base `ℒ_A^2` number term. -/
@[expose] def L2NumTerm.ren {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) : L2NumTerm Γ → L2NumTerm Δ
  | .var v => .var (r v)
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.ren r) (b.ren r)
  | .mul a b => .mul (a.ren r) (b.ren r)
  | .len v => .len (r v)

/-- Evaluate a base `ℒ_A^2` number term in an `L2Interp`. -/
@[expose] def L2NumTerm.eval2 (I : L2Interp.{u}) {Γ : List Sort2} :
    L2NumTerm Γ → Env I.Num I.Str Γ → I.Num
  | .var v, ρ => ρ v
  | .zero, _ => I.zero
  | .one, _ => I.one
  | .add a b, ρ => I.add (a.eval2 I ρ) (b.eval2 I ρ)
  | .mul a b, ρ => I.mul (a.eval2 I ρ) (b.eval2 I ρ)
  | .len v, ρ => I.len (ρ v)

/-- `L2NumTerm.eval2` on `I.toL2Interp` agrees with `L2NumTerm.eval` on `I`. -/
@[simp, scoped grind =]
theorem L2NumTerm.eval2_toL2Interp (I : LFPInterp.{u}) {Γ : List Sort2}
    (t : L2NumTerm Γ) (ρ : Env I.Num I.Str Γ) : t.eval2 I.toL2Interp ρ = t.eval I ρ := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add _ _ iha ihb | mul _ _ iha ihb => simp only [eval2, eval, iha, ihb]

/-- Evaluating a renamed `ℒ_A^2` number term pulls back the environment along the renaming. -/
@[simp, scoped grind =]
theorem L2NumTerm.eval2_ren (I : L2Interp.{u}) {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s)
    (t : L2NumTerm Γ) (ρ : Env I.Num I.Str Δ) :
    (t.ren r).eval2 I ρ = t.eval2 I ⟨fun v => ρ (r v)⟩ := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add _ _ iha ihb | mul _ _ iha ihb => simp only [ren, eval2, iha, ihb]

/-- Bounded formulas of `ℒ_A^2` with bounded number and bounded string quantifiers. -/
inductive BoundedFormula2 : List Sort2 → Type
  | eqNum {Γ} : L2NumTerm Γ → L2NumTerm Γ → BoundedFormula2 Γ
  | eqStr {Γ} : ScopedVar Γ .str → ScopedVar Γ .str → BoundedFormula2 Γ
  | leNum {Γ} : L2NumTerm Γ → L2NumTerm Γ → BoundedFormula2 Γ
  | bit {Γ} : ScopedVar Γ .str → L2NumTerm Γ → BoundedFormula2 Γ
  | not {Γ} : BoundedFormula2 Γ → BoundedFormula2 Γ
  | and {Γ} : BoundedFormula2 Γ → BoundedFormula2 Γ → BoundedFormula2 Γ
  | or {Γ} : BoundedFormula2 Γ → BoundedFormula2 Γ → BoundedFormula2 Γ
  | imp {Γ} : BoundedFormula2 Γ → BoundedFormula2 Γ → BoundedFormula2 Γ
  | bAllNum {Γ} : L2NumTerm Γ → BoundedFormula2 (.num :: Γ) → BoundedFormula2 Γ
  | bExNum {Γ} : L2NumTerm Γ → BoundedFormula2 (.num :: Γ) → BoundedFormula2 Γ
  | bAllStr {Γ} : L2NumTerm Γ → BoundedFormula2 (.str :: Γ) → BoundedFormula2 Γ
  | bExStr {Γ} : L2NumTerm Γ → BoundedFormula2 (.str :: Γ) → BoundedFormula2 Γ

namespace BoundedFormula2

/-- Shorthand `a < b` as a `BoundedFormula2`. -/
@[expose] def ltNum {Γ : List Sort2} (a b : L2NumTerm Γ) : BoundedFormula2 Γ :=
  .and (.leNum a b) (.not (.eqNum a b))

/-- Shorthand biconditional `φ ↔ ψ` as a `BoundedFormula2`. -/
@[expose] def iff {Γ : List Sort2} (φ ψ : BoundedFormula2 Γ) : BoundedFormula2 Γ :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Lift a variable renaming under one bound variable of sort `t`. -/
@[expose] def liftRen {Γ Δ : List Sort2} {t : Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) :
    ∀ {s : Sort2}, ScopedVar (t :: Γ) s → ScopedVar (t :: Δ) s
  | _, .here => .here
  | _, .there v => .there (r v)

/-- Rename free variables in a `BoundedFormula2`. -/
@[expose] def ren {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) :
    BoundedFormula2 Γ → BoundedFormula2 Δ
  | .eqNum a b => .eqNum (a.ren r) (b.ren r)
  | .eqStr X Y => .eqStr (r X) (r Y)
  | .leNum a b => .leNum (a.ren r) (b.ren r)
  | .bit X a => .bit (r X) (a.ren r)
  | .not φ => .not (φ.ren r)
  | .and φ ψ => .and (φ.ren r) (ψ.ren r)
  | .or φ ψ => .or (φ.ren r) (ψ.ren r)
  | .imp φ ψ => .imp (φ.ren r) (ψ.ren r)
  | .bAllNum t φ => .bAllNum (t.ren r) (φ.ren (liftRen r))
  | .bExNum t φ => .bExNum (t.ren r) (φ.ren (liftRen r))
  | .bAllStr t φ => .bAllStr (t.ren r) (φ.ren (liftRen r))
  | .bExStr t φ => .bExStr (t.ren r) (φ.ren (liftRen r))

/-- Semantics of `BoundedFormula2` in an `L2Interp`. -/
@[expose] def Realize (I : L2Interp.{u}) :
    {Γ : List Sort2} → BoundedFormula2 Γ → Env I.Num I.Str Γ → Prop
  | _, .eqNum a b, ρ => a.eval2 I ρ = b.eval2 I ρ
  | _, .eqStr X Y, ρ => ρ X = ρ Y
  | _, .leNum a b, ρ => I.le (a.eval2 I ρ) (b.eval2 I ρ)
  | _, .bit X a, ρ => I.bit (ρ X) (a.eval2 I ρ)
  | _, .not φ, ρ => ¬ φ.Realize I ρ
  | _, .and φ ψ, ρ => φ.Realize I ρ ∧ ψ.Realize I ρ
  | _, .or φ ψ, ρ => φ.Realize I ρ ∨ ψ.Realize I ρ
  | _, .imp φ ψ, ρ => φ.Realize I ρ → ψ.Realize I ρ
  | _, .bAllNum t φ, ρ => ∀ z : I.Num, I.lt z (t.eval2 I ρ) → φ.Realize I (ScopedEnv.cons z ρ)
  | _, .bExNum t φ, ρ => ∃ z : I.Num, I.lt z (t.eval2 I ρ) ∧ φ.Realize I (ScopedEnv.cons z ρ)
  | _, .bAllStr t φ, ρ =>
      ∀ X : I.Str, I.le (I.len X) (t.eval2 I ρ) → φ.Realize I (ScopedEnv.cons X ρ)
  | _, .bExStr t φ, ρ =>
      ∃ X : I.Str, I.le (I.len X) (t.eval2 I ρ) ∧ φ.Realize I (ScopedEnv.cons X ρ)

/-- Semantics of `ltNum`. -/
@[simp, scoped grind =]
theorem realize_ltNum (I : L2Interp.{u}) {Γ : List Sort2} (a b : L2NumTerm Γ)
    (ρ : Env I.Num I.Str Γ) :
    (ltNum a b).Realize I ρ ↔ I.lt (a.eval2 I ρ) (b.eval2 I ρ) := Iff.rfl

/-- Semantics of `iff`. -/
@[simp, scoped grind =]
theorem realize_iff (I : L2Interp.{u}) {Γ : List Sort2} (φ ψ : BoundedFormula2 Γ)
    (ρ : Env I.Num I.Str Γ) :
    (φ.iff ψ).Realize I ρ ↔ (φ.Realize I ρ ↔ ψ.Realize I ρ) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- Extensional equality lemma for pulled-back environments under a renaming. -/
theorem envPull_eq {N S : Type u} {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) {ρ₁ : Env N S Δ} (ρ₂ : Env N S Γ)
    (h : ∀ {s : Sort2} (v : ScopedVar Γ s), ρ₁ (r v) = ρ₂ v) :
    (⟨fun v => ρ₁ (r v)⟩ : Env N S Γ) = ρ₂ := by
  ext s v
  exact h v

/-- Satisfaction commutes with variable renaming on `BoundedFormula2`. -/
@[simp, scoped grind =]
theorem realize_ren (I : L2Interp.{u}) {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s)
    (φ : BoundedFormula2 Γ) (ρ : Env I.Num I.Str Δ) :
    (φ.ren r).Realize I ρ ↔ φ.Realize I ⟨fun v => ρ (r v)⟩ := by
  induction φ generalizing Δ with
  | eqNum _ _ | leNum _ _ | bit _ _ => simp only [ren, Realize, L2NumTerm.eval2_ren]
  | eqStr _ _ => rfl
  | not _ ih => simp only [ren, Realize, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 => simp only [ren, Realize, ih1, ih2]
  | bAllNum _ _ ih | bAllStr _ _ ih =>
    simp only [ren, Realize, L2NumTerm.eval2_ren, ih]
    exact forall_congr' fun _ => imp_congr_right fun _ =>
      iff_of_eq (congrArg _ (envPull_eq _ _ fun v => by cases v <;> rfl))
  | bExNum _ _ ih | bExStr _ _ ih =>
    simp only [ren, Realize, L2NumTerm.eval2_ren, ih]
    exact exists_congr fun _ => and_congr_right fun _ =>
      iff_of_eq (congrArg _ (envPull_eq _ _ fun v => by cases v <;> rfl))

/-- Quantifier-alternation rank predicate `hasRank isSigma i φ` for the generalized bounded
hierarchy (`gΣᵢᴮ` when `isSigma = true`, `gΠᵢᴮ` when `isSigma = false`, closed under bounded
number quantifiers; [CookNguyen2010], §4B-§4C Definition 4.14 and §6B Definition 6.17). -/
@[expose] def hasRank : Bool → ℕ → {Γ : List Sort2} → BoundedFormula2 Γ → Prop
  | _, _, _, .eqNum _ _ | _, _, _, .eqStr _ _ | _, _, _, .leNum _ _ | _, _, _, .bit _ _ => True
  | s, i, _, .not φ => φ.hasRank (!s) i
  | s, i, _, .and φ ψ | s, i, _, .or φ ψ => φ.hasRank s i ∧ ψ.hasRank s i
  | s, i, _, .imp φ ψ => φ.hasRank (!s) i ∧ ψ.hasRank s i
  | s, i, _, .bAllNum _ φ | s, i, _, .bExNum _ φ => φ.hasRank s i
  | _, 0, _, .bAllStr _ _ | _, 0, _, .bExStr _ _ => False
  | true, 1, _, .bExStr _ φ => φ.hasRank true 1
  | true, 1, _, .bAllStr _ _ => False
  | false, 1, _, .bAllStr _ φ => φ.hasRank false 1
  | false, 1, _, .bExStr _ _ => False
  | true, i + 2, _, .bExStr _ φ => φ.hasRank true (i + 2)
  | true, i + 2, _, .bAllStr _ φ => φ.hasRank false (i + 1)
  | false, i + 2, _, .bAllStr _ φ => φ.hasRank false (i + 2)
  | false, i + 2, _, .bExStr _ φ => φ.hasRank true (i + 1)

/-- `IsSigmaB i φ`: `φ` lies in the generalized `Σᵢᴮ` class (`Σ₀ᴮ` when `i = 0`). -/
abbrev IsSigmaB (i : ℕ) {Γ : List Sort2} (φ : BoundedFormula2 Γ) : Prop := φ.hasRank true i

/-- `IsPiB i φ`: `φ` lies in the generalized `Πᵢᴮ` class (`Π₀ᴮ = Σ₀ᴮ` when `i = 0`). -/
abbrev IsPiB (i : ℕ) {Γ : List Sort2} (φ : BoundedFormula2 Γ) : Prop := φ.hasRank false i

/-- `IsSigma0B φ`: `φ` has no string quantifiers (`Σ₀ᴮ`; [CookNguyen2010], §4B-§4C
Definition 4.14). -/
abbrev IsSigma0B {Γ : List Sort2} (φ : BoundedFormula2 Γ) : Prop := φ.hasRank true 0

/-- Existential string quantification preserves `hasRank true (i + 1)`. -/
@[simp] theorem hasRank_bExStr_succ {i : ℕ} {Γ : List Sort2} (t : L2NumTerm Γ)
    {φ : BoundedFormula2 (.str :: Γ)} :
    (BoundedFormula2.bExStr t φ).hasRank true (i + 1) ↔ φ.hasRank true (i + 1) := by
  cases i <;> rfl

/-- At rank `0`, `Σ₀ᴮ` and `Π₀ᴮ` coincide. -/
theorem hasRank_zero_iff {Γ : List Sort2} (φ : BoundedFormula2 Γ) (s : Bool) :
    φ.hasRank s 0 ↔ φ.IsSigma0B := by
  induction φ generalizing s with
  | eqNum _ _ | eqStr _ _ | leNum _ _ | bit _ _ | bAllStr _ _ | bExStr _ _ => exact Iff.rfl
  | not _ ih => exact (ih (!s)).trans (ih false).symm
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact and_congr (ih1 s) (ih2 s)
  | imp _ _ ih1 ih2 => exact and_congr ((ih1 (!s)).trans (ih1 false).symm) (ih2 s)
  | bAllNum _ _ ih | bExNum _ _ ih => exact ih s

/-- `Π₀ᴮ` coincides with `Σ₀ᴮ`. -/
@[simp, scoped grind =]
theorem isPiB_zero_iff {Γ : List Sort2} (φ : BoundedFormula2 Γ) : φ.IsPiB 0 ↔ φ.IsSigma0B :=
  φ.hasRank_zero_iff false

private def strRank (P : ℕ → Prop) : Bool → ℕ → Prop
  | _, 0 => False
  | true, 1 => P 1
  | false, 1 => False
  | true, m + 2 => P (m + 2)
  | false, m + 2 => P (m + 1)

private theorem hasRank_mono_str {P : ℕ → Prop} (h : ∀ j, P j → P (j + 1)) :
    ∀ (eq : Bool) (i : ℕ), (strRank P eq i → strRank P eq (i + 1)) ∧
      (strRank P (!eq) i → strRank P eq (i + 1))
  | _, 0 => ⟨False.elim, False.elim⟩
  | true, 1 => ⟨h 1, False.elim⟩
  | false, 1 => ⟨False.elim, id⟩
  | true, m + 2 => ⟨h (m + 2), fun x => h (m + 2) (h (m + 1) x)⟩
  | false, m + 2 => ⟨h (m + 1), id⟩

/-- Rank monotonicity: every `Σᵢᴮ` / `Πᵢᴮ` formula belongs to the next level of either polarity. -/
theorem hasRank_mono_succ {Γ : List Sort2} (φ : BoundedFormula2 Γ) :
    ∀ (s : Bool) (i : ℕ), (φ.hasRank s i → φ.hasRank s (i + 1)) ∧
      (φ.hasRank (!s) i → φ.hasRank s (i + 1)) := by
  induction φ with
  | eqNum _ _ | eqStr _ _ | leNum _ _ | bit _ _ => exact fun _ _ => ⟨id, id⟩
  | not _ ih => exact fun | false, i => ih true i | true, i => ih false i
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    exact fun s i => ⟨fun ⟨h1, h2⟩ => ⟨(ih1 s i).1 h1, (ih2 s i).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(ih1 s i).2 h1, (ih2 s i).2 h2⟩⟩
  | imp _ _ ih1 ih2 =>
    exact fun
      | false, i => ⟨fun ⟨a, b⟩ => ⟨(ih1 true i).1 a, (ih2 false i).1 b⟩,
          fun ⟨a, b⟩ => ⟨(ih1 true i).2 a, (ih2 false i).2 b⟩⟩
      | true, i => ⟨fun ⟨a, b⟩ => ⟨(ih1 false i).1 a, (ih2 true i).1 b⟩,
          fun ⟨a, b⟩ => ⟨(ih1 false i).2 a, (ih2 true i).2 b⟩⟩
  | bAllNum _ _ ih | bExNum _ _ ih => exact fun s i => ih s i
  | bAllStr _ _ ih =>
    intro s i
    have h := hasRank_mono_str (fun j => (ih false j).1) (!s) i
    cases s <;> cases i with | zero => exact h | succ m => cases m <;> exact h
  | bExStr _ _ ih =>
    intro s i
    have h := hasRank_mono_str (fun j => (ih true j).1) s i
    cases s <;> cases i with | zero => exact h | succ m => cases m <;> exact h

/-- Monotonicity `i ≤ j → Σᵢᴮ ⊆ Σⱼᴮ`. -/
theorem IsSigmaB.mono {i j : ℕ} (hij : i ≤ j) {Γ : List Sort2} {φ : BoundedFormula2 Γ}
    (h : φ.IsSigmaB i) : φ.IsSigmaB j := by
  induction hij with
  | refl => exact h
  | step _ ih => exact (φ.hasRank_mono_succ true _).1 ih

/-- Every `Σ₀ᴮ` formula belongs to `Σᵢᴮ` for every `i`. -/
theorem IsSigma0B.toSigmaB {Γ : List Sort2} {φ : BoundedFormula2 Γ} (h : φ.IsSigma0B) (i : ℕ) :
    φ.IsSigmaB i := IsSigmaB.mono (Nat.zero_le i) h

/-- Every `Σ₀ᴮ` formula belongs to `Πᵢᴮ` for every `i`. -/
theorem IsSigma0B.toPiB {Γ : List Sort2} {φ : BoundedFormula2 Γ} (h : φ.IsSigma0B) (i : ℕ) :
    φ.IsPiB i := by
  cases i with
  | zero => exact (φ.isPiB_zero_iff).mpr h
  | succ k => exact (φ.hasRank_mono_succ false k).2 (h.toSigmaB k)

/-- Every `Πᵢᴮ` formula belongs to `Σᵢ₊₁ᴮ`. -/
theorem IsPiB.toSigmaB_succ {i : ℕ} {Γ : List Sort2} {φ : BoundedFormula2 Γ} (h : φ.IsPiB i) :
    φ.IsSigmaB (i + 1) := (φ.hasRank_mono_succ true i).2 h

/-- Variable renaming preserves `hasRank`. -/
theorem hasRank_ren {Γ Δ : List Sort2} (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s)
    (φ : BoundedFormula2 Γ) (s : Bool) (i : ℕ) : (φ.ren r).hasRank s i ↔ φ.hasRank s i := by
  induction φ generalizing Δ s i with
  | eqNum _ _ | eqStr _ _ | leNum _ _ | bit _ _ => rfl
  | not _ ih => exact ih r (!s) i
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact and_congr (ih1 r s i) (ih2 r s i)
  | imp _ _ ih1 ih2 => exact and_congr (ih1 r (!s) i) (ih2 r s i)
  | bAllNum _ _ ih | bExNum _ _ ih => exact ih (liftRen r) s i
  | bAllStr _ _ ih | bExStr _ _ ih =>
    match s, i with
    | _, 0 => rfl
    | false, 1 | true, 1 | false, _ + 2 | true, _ + 2 => simp only [ren, hasRank, ih]

/-- Variable renaming preserves `IsSigmaB`. -/
theorem IsSigmaB.ren {i : ℕ} {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) {φ : BoundedFormula2 Γ}
    (h : φ.IsSigmaB i) : (φ.ren r).IsSigmaB i := (φ.hasRank_ren r true i).mpr h

/-- Variable renaming preserves `IsSigma0B`. -/
theorem IsSigma0B.ren {Γ Δ : List Sort2} (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s)
    {φ : BoundedFormula2 Γ} (h : φ.IsSigma0B) : (φ.ren r).IsSigma0B :=
  (φ.hasRank_ren r true 0).mpr h

/-- Embed a `Σ₀ᴮ` `BoundedFormula2` into `VPV.lean`'s `Sigma0BFormula`. -/
def toSigma0B : {Γ : List Sort2} → (φ : BoundedFormula2 Γ) → φ.IsSigma0B → Sigma0BFormula Γ
  | _, .eqNum a b, _ => .eqNum a.toLFP b.toLFP
  | _, .eqStr X Y, _ => .eqStr (.svar X) (.svar Y)
  | _, .leNum a b, _ => .leNum a.toLFP b.toLFP
  | _, .bit X a, _ => .bit (.svar X) a.toLFP
  | _, .not φ, h => .not (φ.toSigma0B ((φ.hasRank_zero_iff false).mp h))
  | _, .and φ ψ, h => .and (φ.toSigma0B h.1) (ψ.toSigma0B h.2)
  | _, .or φ ψ, h => .or (φ.toSigma0B h.1) (ψ.toSigma0B h.2)
  | _, .imp φ ψ, h => .imp (φ.toSigma0B ((φ.hasRank_zero_iff false).mp h.1)) (ψ.toSigma0B h.2)
  | _, .bAllNum t φ, h => .bAll t.toLFP (φ.toSigma0B h)
  | _, .bExNum t φ, h => .bEx t.toLFP (φ.toSigma0B h)
  | _, .bAllStr _ _, h => False.elim h
  | _, .bExStr _ _, h => False.elim h

/-- `toSigma0B` preserves satisfaction across `LFPInterp.toL2Interp`. -/
@[simp]
theorem realize_toSigma0B (I : LFPInterp.{u}) {Γ : List Sort2} (φ : BoundedFormula2 Γ)
    (h : φ.IsSigma0B) (ρ : Env I.Num I.Str Γ) :
    (φ.toSigma0B h).Realize I ρ ↔ φ.Realize I.toL2Interp ρ := by
  induction φ with
  | eqNum _ _ | leNum _ _ | bit _ _ =>
    simp only [toSigma0B, Sigma0BFormula.Realize, Realize, L2NumTerm.eval_toLFP,
      L2NumTerm.eval2_toL2Interp, LFPStrTerm.eval]
  | eqStr _ _ => rfl
  | not _ ih => exact not_congr (ih _ ρ)
  | and _ _ ih1 ih2 => exact and_congr (ih1 h.1 ρ) (ih2 h.2 ρ)
  | or _ _ ih1 ih2 => exact or_congr (ih1 h.1 ρ) (ih2 h.2 ρ)
  | imp _ _ ih1 ih2 => exact imp_congr (ih1 _ ρ) (ih2 h.2 ρ)
  | bAllNum _ _ ih =>
    simp only [toSigma0B, Sigma0BFormula.Realize, Realize, L2NumTerm.eval_toLFP,
      L2NumTerm.eval2_toL2Interp, ih h]
    rfl
  | bExNum _ _ ih =>
    simp only [toSigma0B, Sigma0BFormula.Realize, Realize, L2NumTerm.eval_toLFP,
      L2NumTerm.eval2_toL2Interp, ih h]
    rfl
  | bAllStr _ _ | bExStr _ _ => exact False.elim h

end BoundedFormula2

/-! ### 3. Named-Field Model Structures (`2-BASIC`, `V^i`) and `VPV` Embeddings -/

/-- A model of Cook and Nguyen's base two-sorted theory `2-BASIC` ([CookNguyen2010], §5A Figure 2,
axioms `B1`-`B12`, `L1`, `L2`, and `SE`). -/
structure TwoBasicModel extends L2Interp.{u} where
  /-- `B1`: `x + 1 ≠ 0`. -/
  b1 : ∀ x : Num, add x one ≠ zero
  /-- `B2`: `x + 1 = y + 1 → x = y`. -/
  b2 : ∀ x y : Num, add x one = add y one → x = y
  /-- `B3`: `x + 0 = x`. -/
  b3 : ∀ x : Num, add x zero = x
  /-- `B4`: `x + (y + 1) = (x + y) + 1`. -/
  b4 : ∀ x y : Num, add x (add y one) = add (add x y) one
  /-- `B5`: `x · 0 = 0`. -/
  b5 : ∀ x : Num, mul x zero = zero
  /-- `B6`: `x · (y + 1) = (x · y) + x`. -/
  b6 : ∀ x y : Num, mul x (add y one) = add (mul x y) x
  /-- `B7`: antisymmetry of `≤`. -/
  b7 : ∀ x y : Num, le x y → le y x → x = y
  /-- `B8`: `x ≤ x + y`. -/
  b8 : ∀ x y : Num, le x (add x y)
  /-- `B9`: `0 ≤ x`. -/
  b9 : ∀ x : Num, le zero x
  /-- `B10`: totality of `≤`. -/
  b10 : ∀ x y : Num, le x y ∨ le y x
  /-- `B11`: `x ≤ y ↔ x < y + 1`. -/
  b11 : ∀ x y : Num, le x y ↔ toL2Interp.lt x (add y one)
  /-- `B12`: every nonzero number has a predecessor `≤ x`. -/
  b12 : ∀ {x : Num}, x ≠ zero → ∃ y : Num, le y x ∧ add y one = x
  /-- `L1`: `X(y) → y < |X|`. -/
  l1 : ∀ (X : Str) (y : Num), bit X y → toL2Interp.lt y (len X)
  /-- `L2`: `y + 1 = |X| → X(y)`. -/
  l2 : ∀ (X : Str) (y : Num), add y one = len X → bit X y
  /-- `SE`: string extensionality. -/
  se : ∀ (X Y : Str), len X = len Y →
    (∀ i : Num, toL2Interp.lt i (len X) → (bit X i ↔ bit Y i)) → X = Y

/-- A model of Cook and Nguyen's bounded comprehension theory `V^i = 2-BASIC + Σᵢᴮ-COMP`
([CookNguyen2010], §5A Definitions 5.2-5.3). -/
structure ViModel (i : ℕ) extends TwoBasicModel.{u} where
  /-- `Σᵢᴮ-COMP`: every `Σᵢᴮ`-definable predicate cut at `y` forms a string of length `≤ y`. -/
  comp : ∀ {Δ : List Sort2} (φ : BoundedFormula2 (.num :: Δ)), φ.IsSigmaB i →
    ∀ (ρ : Env Num Str Δ) (y : Num), ∃ X : Str, le (len X) y ∧
      ∀ z : Num, bit X z ↔ toL2Interp.lt z y ∧ φ.Realize toL2Interp (ScopedEnv.cons z ρ)

/-- The base two-sorted theory `V^0 = 2-BASIC + Σ₀ᴮ-COMP` ([CookNguyen2010], §5A). -/
abbrev V0Model.{v} := ViModel.{v} 0

/-- Every `VPVModel` restricts to a `TwoBasicModel`. -/
abbrev VPVModel.toTwoBasicModel (M : VPVModel.{u}) : TwoBasicModel.{u} where
  toL2Interp := M.toLFPInterp.toL2Interp
  b1 := M.b1
  b2 := M.b2
  b3 := M.b3
  b4 := M.b4
  b5 := M.b5
  b6 := M.b6
  b7 := M.b7
  b8 := M.b8
  b9 := M.b9
  b10 := M.b10
  b11 := M.b11
  b12 := fun hx => M.b12 hx
  l1 := M.l1
  l2 := M.l2
  se := fun _ _ hlen hbits => M.se hlen hbits

/-- `V^0 ≤ VPV`: every `VPVModel` is a `V0Model`. -/
abbrev VPVModel.toV0Model (M : VPVModel.{u}) : V0Model.{u} where
  toTwoBasicModel := M.toTwoBasicModel
  comp := fun φ hφ ρ y => by
    obtain ⟨X, hlen, hbit⟩ := M.sigma0B_comp (φ.toSigma0B hφ) ρ y
    refine ⟨X, hlen, fun z => ⟨fun h => ?_, fun ⟨hzy, hφz⟩ => (hbit z hzy).mpr
      ((BoundedFormula2.realize_toSigma0B M.toLFPInterp φ hφ _).mpr hφz)⟩⟩
    have hlt : M.lt z y := ⟨M.le_trans (M.l1 X z h).1 hlen,
      fun e => (M.l1 X z h).2 (M.b7 _ _ (M.l1 X z h).1 (e ▸ hlen))⟩
    exact ⟨hlt, (BoundedFormula2.realize_toSigma0B M.toLFPInterp φ hφ _).mp ((hbit z hlt).mp h)⟩

/-! ### 4. Order, Commutative Semiring, and Comprehension Bootstrapping in `2-BASIC` and `V^i` -/

namespace TwoBasicModel

variable (M : TwoBasicModel.{u})

/-- `x + 0 = x` (axiom `B3`). -/
@[simp, scoped grind =] theorem add_zero (x : M.Num) : M.add x M.zero = x := M.b3 x

/-- `x · 0 = 0` (axiom `B5`). -/
@[simp, scoped grind =] theorem mul_zero (x : M.Num) : M.mul x M.zero = M.zero := M.b5 x

/-- Reflexivity of `≤` in any `TwoBasicModel`. -/
@[simp] theorem le_refl (x : M.Num) : M.le x x := (M.b10 x x).elim id id

/-- Zero is least under `≤`. -/
@[simp] theorem zero_le (x : M.Num) : M.le M.zero x := M.b9 x

/-- `x < x + 1`. -/
theorem lt_succ_self (x : M.Num) : M.lt x (M.add x M.one) := (M.b11 x x).mp (M.le_refl x)
scoped grind_pattern lt_succ_self => M.add x M.one

/-- `x < y + 1 → x ≤ y`. -/
theorem le_of_lt_succ {x y : M.Num} (h : M.lt x (M.add y M.one)) : M.le x y := (M.b11 x y).mpr h

/-- `x ≤ y → ¬(y < x)`. -/
theorem not_lt_of_le {x y : M.Num} (h : M.le x y) : ¬ M.lt y x :=
  fun hlt => hlt.2 (M.b7 y x hlt.1 h)

/-- `x < y → ¬(y ≤ x)`. -/
theorem not_le_of_lt {x y : M.Num} (h : M.lt x y) : ¬ M.le y x :=
  fun hle => h.2 (M.b7 x y h.1 hle)

/-- `¬(x ≤ y) ↔ y < x`. -/
theorem not_le_iff_lt {x y : M.Num} : ¬ M.le x y ↔ M.lt y x :=
  ⟨fun h => (M.b10 x y).elim (absurd · h) fun hyx => ⟨hyx, fun e => h (e ▸ M.le_refl x)⟩,
    M.not_le_of_lt⟩

/-- `¬(x < y) ↔ y ≤ x`. -/
theorem not_lt_iff_le {x y : M.Num} : ¬ M.lt x y ↔ M.le y x := by
  refine ⟨fun h => (M.b10 x y).elim (fun hxy => ?_) id, M.not_lt_of_le⟩
  by_cases heq : x = y
  · exact heq ▸ M.le_refl x
  · exact absurd ⟨hxy, heq⟩ h

/-- `x ≤ 0 → x = 0`. -/
theorem eq_zero_of_le_zero {x : M.Num} (h : M.le x M.zero) : x = M.zero := M.b7 x M.zero h (M.b9 x)

/-- `x ≤ 0 ↔ x = 0`. -/
@[simp, scoped grind =] theorem le_zero_iff {x : M.Num} : M.le x M.zero ↔ x = M.zero :=
  ⟨M.eq_zero_of_le_zero, fun h => h ▸ M.le_refl M.zero⟩

/-- No number is strictly below `0`. -/
@[simp] theorem not_lt_zero (x : M.Num) : ¬ M.lt x M.zero :=
  fun h => h.2 (M.eq_zero_of_le_zero h.1)

/-- Every nonzero number is strictly positive. -/
theorem zero_lt_of_ne_zero {x : M.Num} (hx : x ≠ M.zero) : M.lt M.zero x := ⟨M.b9 x, hx.symm⟩

/-- `x < y → x + 1 ≤ y` in any `TwoBasicModel`. -/
theorem succ_le_of_lt {x y : M.Num} (h : M.lt x y) : M.le (M.add x M.one) y :=
  M.not_lt_iff_le.mp fun hy => M.not_le_of_lt h ((M.b11 y x).mpr hy)

/-- `x + 1 ≤ y ↔ x < y` in any `TwoBasicModel`. -/
theorem succ_le_iff_lt {x y : M.Num} : M.le (M.add x M.one) y ↔ M.lt x y :=
  ⟨fun h => M.not_le_iff_lt.mp fun hyx => M.not_lt_of_le h ((M.b11 y x).mp hyx), M.succ_le_of_lt⟩

/-- `0 < 1` in every `TwoBasicModel`. -/
theorem zero_lt_one : M.lt M.zero M.one :=
  ⟨M.b9 M.one, fun h => M.b1 M.zero ((congrArg (M.add M.zero) h.symm).trans (M.b3 M.zero))⟩

/-- `x ≤ x + y` (axiom `B8`). -/
theorem le_add_right (x y : M.Num) : M.le x (M.add x y) := M.b8 x y
scoped grind_pattern le_add_right => M.add x y

/-- A sum is zero iff both summands are zero in any `TwoBasicModel`. -/
theorem add_eq_zero_iff {x y : M.Num} : M.add x y = M.zero ↔ x = M.zero ∧ y = M.zero :=
  ⟨fun h => ⟨M.eq_zero_of_le_zero (h ▸ M.b8 x y), Classical.byContradiction fun hy => by
      obtain ⟨p, _, hp⟩ := M.b12 hy
      exact M.b1 (M.add x p) ((M.b4 x p).symm.trans ((congrArg (M.add x) hp).trans h))⟩,
    fun ⟨hx, hy⟩ => by rw [hx, hy, M.b3]⟩

/-- Full bit extensionality on strings in any `TwoBasicModel`. -/
theorem str_ext {X Y : M.Str} (h : ∀ i : M.Num, M.bit X i ↔ M.bit Y i) : X = Y := by
  have hle : ∀ A B : M.Str, (∀ i, M.bit A i ↔ M.bit B i) → M.le (M.len A) (M.len B) :=
    fun A B hab => M.not_lt_iff_le.mp fun hlt => by
      have hA0 : M.len A ≠ M.zero := fun h0 => M.not_lt_zero (M.len B) (h0 ▸ hlt)
      obtain ⟨p, _, hp⟩ := M.b12 hA0
      exact M.not_le_of_lt (M.l1 B p ((hab p).mp (M.l2 A p hp)))
        ((M.b11 (M.len B) p).mpr (hp.symm ▸ hlt))
  exact M.se X Y (M.b7 _ _ (hle X Y h) (hle Y X fun i => (h i).symm)) fun i _ => h i

/-- Asymmetry of `strLt`. -/
theorem strLt_asymm {X Y : M.Str} (hxy : M.strLt X Y) : ¬ M.strLt Y X := by
  rintro ⟨m₂, hny₂, hx₂, hhi₂⟩
  rcases hxy with ⟨m₁, hnx₁, hy₁, hhi₁⟩
  by_cases h12 : M.lt m₁ m₂
  · exact hny₂ ((hhi₁ m₂ h12).mp hx₂)
  · by_cases heq : m₁ = m₂
    · exact hnx₁ (heq ▸ hx₂)
    · exact hnx₁ ((hhi₂ m₁ ⟨M.not_lt_iff_le.mp h12, Ne.symm heq⟩).mp hy₁)

/-- Antisymmetry of `strLe` ([CookNguyen2010], §8C Exercise 8.40(b)). -/
theorem strLe_antisymm {X Y : M.Str} (hxy : M.strLe X Y) (hyx : M.strLe Y X) : X = Y :=
  hxy.elim id fun h1 => hyx.elim Eq.symm fun h2 => absurd h2 (M.strLt_asymm h1)

private theorem ind_of_comp (P : M.Num → Prop) (y : M.Num)
    (hcomp : ∃ X : M.Str, M.le (M.len X) y ∧ ∀ z : M.Num, M.bit X z ↔ M.lt z y ∧ P z)
    (h0 : P M.zero) (hstep : ∀ x : M.Num, P x → P (M.add x M.one)) : P y := by
  by_contra hny
  obtain ⟨X, hXlen, hXbit⟩ := hcomp
  have hX0 : M.bit X M.zero := (hXbit M.zero).mpr ⟨⟨M.b9 y, fun h => hny (h.symm ▸ h0)⟩, h0⟩
  have hlen0 : M.len X ≠ M.zero := fun h => M.not_lt_zero M.zero (h ▸ M.l1 X M.zero hX0)
  obtain ⟨m, _, hm⟩ := M.b12 hlen0
  have hPlen : P (M.len X) := hm ▸ hstep m ((hXbit m).mp (M.l2 X m hm)).2
  exact M.lt_irrefl (M.len X)
    (M.l1 X (M.len X) ((hXbit (M.len X)).mpr ⟨⟨hXlen, fun heq => hny (heq ▸ hPlen)⟩, hPlen⟩))

end TwoBasicModel

namespace ViModel

/-- Restrict a `V^j` model to `V^i` whenever `i ≤ j`. -/
@[expose] def toViModelLe {i j : ℕ} (hij : i ≤ j) (M : ViModel.{u} j) : ViModel.{u} i where
  toTwoBasicModel := M.toTwoBasicModel
  comp φ hφ := M.comp φ (hφ.mono hij)

/-- Every `V^i` model is a `V^0` model. -/
@[expose] def toV0Model {i : ℕ} (M : ViModel.{u} i) : V0Model.{u} := M.toViModelLe (Nat.zero_le i)

/-- `Σ₀ᴮ-COMP` holds directly in every `V^i` model. -/
theorem comp0 {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) (y : M.Num) :
    ∃ X : M.Str, M.le (M.len X) y ∧
      ∀ z : M.Num, M.bit X z ↔ M.lt z y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) :=
  M.comp φ (hφ.toSigmaB i) ρ y

/-- `Πᵢᴮ-COMP` follows from `Σᵢᴮ-COMP` by complementing the `Σᵢᴮ` witness with `Σ₀ᴮ-COMP`. -/
theorem piIB_comp {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsPiB i) (ρ : Env M.Num M.Str Δ) (y : M.Num) :
    ∃ X : M.Str, M.le (M.len X) y ∧
      ∀ z : M.Num, M.bit X z ↔ M.lt z y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := by
  obtain ⟨U, _, hUbit⟩ := M.comp (.not φ) hφ ρ y
  let ψ : BoundedFormula2 [.num, .str] := .not (.bit (.there .here) (.var .here))
  obtain ⟨X, hXlen, hXbit⟩ := M.comp0 ψ (by trivial) (ScopedEnv.cons U ScopedEnv.empty) y
  refine ⟨X, hXlen, fun z => ?_⟩
  rw [hXbit z]
  change M.lt z y ∧ ¬ M.bit U z ↔ _
  rw [hUbit z]
  exact ⟨fun ⟨hzy, hn⟩ => ⟨hzy, Classical.byContradiction fun h => hn ⟨hzy, h⟩⟩,
    fun ⟨hzy, h⟩ => ⟨hzy, fun ⟨_, hn⟩ => hn h⟩⟩

/-- `Σᵢᴮ-IND` holds in every `V^i` model ([CookNguyen2010], §5A Corollary 5.8). -/
theorem sigmaIB_ind {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ)
    (h0 : φ.Realize M.toL2Interp (ScopedEnv.cons M.zero ρ))
    (hstep : ∀ x : M.Num, φ.Realize M.toL2Interp (ScopedEnv.cons x ρ) →
      φ.Realize M.toL2Interp (ScopedEnv.cons (M.add x M.one) ρ))
    (y : M.Num) : φ.Realize M.toL2Interp (ScopedEnv.cons y ρ) :=
  M.toTwoBasicModel.ind_of_comp (fun z => φ.Realize M.toL2Interp (ScopedEnv.cons z ρ)) y
    (M.comp φ hφ ρ y) h0 hstep

/-- `Πᵢᴮ-IND` holds in every `V^i` model. -/
theorem piIB_ind {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsPiB i) (ρ : Env M.Num M.Str Δ)
    (h0 : φ.Realize M.toL2Interp (ScopedEnv.cons M.zero ρ))
    (hstep : ∀ x : M.Num, φ.Realize M.toL2Interp (ScopedEnv.cons x ρ) →
      φ.Realize M.toL2Interp (ScopedEnv.cons (M.add x M.one) ρ))
    (y : M.Num) : φ.Realize M.toL2Interp (ScopedEnv.cons y ρ) :=
  M.toTwoBasicModel.ind_of_comp (fun z => φ.Realize M.toL2Interp (ScopedEnv.cons z ρ)) y
    (M.piIB_comp φ hφ ρ y) h0 hstep

/-- Transitivity of `≤` in any `V^i` model (via `Σ₀ᴮ-IND`). -/
theorem le_trans {i : ℕ} (M : ViModel.{u} i) {x y z : M.Num}
    (hxy : M.le x y) (hyz : M.le y z) : M.le x z := by
  let φ : BoundedFormula2 [.num, .num, .num] :=
    .imp (.leNum (.var (.there .here)) (.var (.there (.there .here))))
      (.imp (.leNum (.var (.there (.there .here))) (.var .here))
        (.leNum (.var (.there .here)) (.var .here)))
  refine M.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB i)
    (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty))
    (fun h1 h2 => M.eq_zero_of_le_zero h2 ▸ h1)
    (fun k ih h1 h2 => by
      by_cases heq : y = M.add k M.one
      · exact heq ▸ h1
      · exact ((M.b11 x k).mp (ih h1 ((M.b11 y k).mpr ⟨h2, heq⟩))).1) z hxy hyz

/-- `x < y → y ≤ z → x < z` in any `V^i` model. -/
theorem lt_of_lt_of_le {i : ℕ} (M : ViModel.{u} i) {x y z : M.Num}
    (hxy : M.lt x y) (hyz : M.le y z) : M.lt x z :=
  ⟨M.le_trans hxy.1 hyz, fun hxz => hxy.2 (M.b7 x y hxy.1 (hxz ▸ hyz))⟩

/-- `x ≤ y → y < z → x < z` in any `V^i` model. -/
theorem lt_of_le_of_lt {i : ℕ} (M : ViModel.{u} i) {x y z : M.Num}
    (hxy : M.le x y) (hyz : M.lt y z) : M.lt x z :=
  ⟨M.le_trans hxy hyz.1, fun hxz => hyz.2 (M.b7 y z hyz.1 (hxz ▸ hxy))⟩

/-- Transitivity of `<` in any `V^i` model. -/
theorem lt_trans {i : ℕ} (M : ViModel.{u} i) {x y z : M.Num}
    (hxy : M.lt x y) (hyz : M.lt y z) : M.lt x z := M.lt_of_lt_of_le hxy hyz.1

/-- `0 + x = x` in any `V^i` model. -/
@[simp, scoped grind =]
theorem zero_add {i : ℕ} (M : ViModel.{u} i) (y : M.Num) : M.add M.zero y = y :=
  M.sigmaIB_ind (.eqNum (.add .zero (.var .here)) (.var .here))
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB i) ScopedEnv.empty (M.b3 M.zero)
    (fun k (ih : M.add M.zero k = k) => (M.b4 M.zero k).trans (congrArg (M.add · M.one) ih)) y

/-- `(x + 1) + y = (x + y) + 1` in any `V^i` model. -/
theorem succ_add {i : ℕ} (M : ViModel.{u} i) (x y : M.Num) :
    M.add (M.add x M.one) y = M.add (M.add x y) M.one :=
  M.sigmaIB_ind (.eqNum (.add (.add (.var (.there .here)) .one) (.var .here))
      (.add (.add (.var (.there .here)) (.var .here)) .one))
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB i) (ScopedEnv.cons x ScopedEnv.empty)
    ((M.b3 _).trans (congrArg (M.add · M.one) (M.b3 x).symm))
    (fun k (ih : M.add (M.add x M.one) k = M.add (M.add x k) M.one) =>
      (M.b4 _ k).trans
        ((congrArg (M.add · M.one) ih).trans (congrArg (M.add · M.one) (M.b4 x k).symm))) y

private theorem op_comm_of_step {i : ℕ} (M : ViModel.{u} i)
    (opT : ∀ {Γ}, L2NumTerm Γ → L2NumTerm Γ → L2NumTerm Γ) (op : M.Num → M.Num → M.Num)
    (heval : ∀ {Γ} (a b : L2NumTerm Γ) (ρ : Env M.Num M.Str Γ),
      (opT a b).eval2 M.toL2Interp ρ = op (a.eval2 M.toL2Interp ρ) (b.eval2 M.toL2Interp ρ))
    (x y : M.Num) (h0 : op x M.zero = op M.zero x)
    (hstep : ∀ k, op x k = op k x → op x (M.add k M.one) = op (M.add k M.one) x) :
    op x y = op y x := by
  let φ : BoundedFormula2 [.num, .num] :=
    .eqNum (opT (.var (.there .here)) (.var .here)) (opT (.var .here) (.var (.there .here)))
  have hφ : ∀ k : M.Num, φ.Realize M.toL2Interp
      (ScopedEnv.cons k (ScopedEnv.cons x ScopedEnv.empty)) ↔ op x k = op k x := fun _ => by
    dsimp only [φ, BoundedFormula2.Realize]
    rw [heval, heval]
    rfl
  exact (hφ y).mp (M.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB i)
    (ScopedEnv.cons x ScopedEnv.empty) ((hφ M.zero).mpr h0)
    (fun k ih => (hφ _).mpr (hstep k ((hφ k).mp ih))) y)

private theorem op_assoc_of_step {i : ℕ} (M : ViModel.{u} i)
    (opT : ∀ {Γ}, L2NumTerm Γ → L2NumTerm Γ → L2NumTerm Γ) (op : M.Num → M.Num → M.Num)
    (heval : ∀ {Γ} (a b : L2NumTerm Γ) (ρ : Env M.Num M.Str Γ),
      (opT a b).eval2 M.toL2Interp ρ = op (a.eval2 M.toL2Interp ρ) (b.eval2 M.toL2Interp ρ))
    (x y z : M.Num) (h0 : op (op x y) M.zero = op x (op y M.zero))
    (hstep : ∀ k, op (op x y) k = op x (op y k) →
      op (op x y) (M.add k M.one) = op x (op y (M.add k M.one))) :
    op (op x y) z = op x (op y z) := by
  let φ : BoundedFormula2 [.num, .num, .num] :=
    .eqNum (opT (opT (.var (.there .here)) (.var (.there (.there .here)))) (.var .here))
      (opT (.var (.there .here)) (opT (.var (.there (.there .here))) (.var .here)))
  have hφ : ∀ k : M.Num, φ.Realize M.toL2Interp
      (ScopedEnv.cons k (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty))) ↔
      op (op x y) k = op x (op y k) := fun _ => by
    dsimp only [φ, BoundedFormula2.Realize]
    rw [heval, heval, heval, heval]
    rfl
  exact (hφ z).mp (M.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB i)
    (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty)) ((hφ M.zero).mpr h0)
    (fun k ih => (hφ _).mpr (hstep k ((hφ k).mp ih))) z)

/-- Commutativity of addition in any `V^i` model. -/
theorem add_comm {i : ℕ} (M : ViModel.{u} i) (x y : M.Num) : M.add x y = M.add y x :=
  M.op_comm_of_step .add M.add (fun _ _ _ => rfl) x y ((M.b3 x).trans (M.zero_add x).symm)
    fun k ih => (M.b4 x k).trans ((congrArg (M.add · M.one) ih).trans (M.succ_add k x).symm)

/-- Associativity of addition in any `V^i` model. -/
theorem add_assoc {i : ℕ} (M : ViModel.{u} i) (x y z : M.Num) :
    M.add (M.add x y) z = M.add x (M.add y z) :=
  M.op_assoc_of_step .add M.add (fun _ _ _ => rfl) x y z
    ((M.b3 _).trans (congrArg (M.add x) (M.b3 y).symm))
    fun k ih => (M.b4 _ k).trans ((congrArg (M.add · M.one) ih).trans
      ((M.b4 x _).symm.trans (congrArg (M.add x) (M.b4 y k).symm)))

/-- Left-commutativity of addition `x + (y + z) = y + (x + z)` in any `V^i` model. -/
theorem add_left_comm {i : ℕ} (M : ViModel.{u} i) (x y z : M.Num) :
    M.add x (M.add y z) = M.add y (M.add x z) := by
  rw [← M.add_assoc, M.add_comm x y, M.add_assoc]

/-- `y ≤ x + y` in any `V^i` model. -/
theorem le_add_left {i : ℕ} (M : ViModel.{u} i) (x y : M.Num) : M.le y (M.add x y) :=
  M.add_comm y x ▸ M.b8 y x
scoped grind_pattern le_add_left => M.add x y

/-- Left cancellation of addition in any `V^i` model. -/
theorem add_left_cancel {i : ℕ} (M : ViModel.{u} i) {x y z : M.Num}
    (h : M.add x y = M.add x z) : y = z :=
  M.sigmaIB_ind
    (.imp (.eqNum (.add (.var .here) (.var (.there .here)))
        (.add (.var .here) (.var (.there (.there .here)))))
      (.eqNum (.var (.there .here)) (.var (.there (.there .here)))))
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB i)
    (ScopedEnv.cons y (ScopedEnv.cons z ScopedEnv.empty))
    (fun (h0 : M.add M.zero y = M.add M.zero z) => by rwa [M.zero_add, M.zero_add] at h0)
    (fun k ih (hk1 : M.add (M.add k M.one) y = M.add (M.add k M.one) z) =>
      ih (M.b2 _ _ (by rwa [M.succ_add, M.succ_add] at hk1))) x h

/-- Right cancellation of addition in any `V^i` model. -/
theorem add_right_cancel {i : ℕ} (M : ViModel.{u} i) {x y z : M.Num}
    (h : M.add x z = M.add y z) : x = y :=
  M.add_left_cancel (by rwa [M.add_comm z x, M.add_comm z y])

/-- Existence of truncated difference `y ≤ x → ∃ d, d + y = x` in any `V^i` model. -/
theorem exists_add_eq_of_le {i : ℕ} (M : ViModel.{u} i) {x y : M.Num} (h : M.le y x) :
    ∃ d : M.Num, M.add d y = x := by
  let φ : BoundedFormula2 [.num, .num] :=
    .imp (.leNum (.var (.there .here)) (.var .here))
      (.bExNum (.add (.var .here) .one)
        (.eqNum (.add (.var .here) (.var (.there (.there .here)))) (.var (.there .here))))
  obtain ⟨d, _, hd⟩ := M.sigmaIB_ind φ ((by trivial : φ.IsSigma0B).toSigmaB i)
    (ScopedEnv.cons y ScopedEnv.empty)
    (fun (hy0 : M.le y M.zero) => ⟨M.zero, M.lt_succ_self M.zero, by
      change M.add M.zero y = M.zero
      rw [M.zero_add, M.eq_zero_of_le_zero hy0]⟩)
    (fun k ih (hyk1 : M.le y (M.add k M.one)) => by
      by_cases heq : y = M.add k M.one
      · refine ⟨M.zero, (M.b11 M.zero _).mp (M.b9 _), ?_⟩
        change M.add M.zero y = M.add k M.one
        rw [M.zero_add, heq]
      · obtain ⟨d, (hdlt : M.lt d (M.add k M.one)), (hd : M.add d y = k)⟩ :=
          ih ((M.b11 y k).mpr ⟨hyk1, heq⟩)
        refine ⟨M.add d M.one, (M.b11 _ _).mp (M.succ_le_of_lt hdlt), ?_⟩
        change M.add (M.add d M.one) y = M.add k M.one
        rw [M.succ_add, hd]) x h
  exact ⟨d, hd⟩

/-- Addition is monotone in both arguments in any `V^i` model. -/
theorem add_le_add {i : ℕ} (M : ViModel.{u} i) {x₁ x₂ y₁ y₂ : M.Num}
    (hx : M.le x₁ x₂) (hy : M.le y₁ y₂) : M.le (M.add x₁ y₁) (M.add x₂ y₂) := by
  obtain ⟨d₁, hd₁⟩ := M.exists_add_eq_of_le hx
  obtain ⟨d₂, hd₂⟩ := M.exists_add_eq_of_le hy
  have hsum : M.add (M.add x₁ y₁) (M.add d₁ d₂) = M.add x₂ y₂ := by
    rw [← hd₁, ← hd₂, M.add_assoc, M.add_left_comm y₁ d₁ d₂, ← M.add_assoc,
      M.add_comm x₁ d₁, M.add_comm y₁ d₂]
  exact hsum ▸ M.b8 (M.add x₁ y₁) (M.add d₁ d₂)

/-- Strict monotonicity of addition on the left in any `V^i` model. -/
theorem add_lt_add_left {i : ℕ} (M : ViModel.{u} i) {a b : M.Num} (h : M.lt a b) (c : M.Num) :
    M.lt (M.add c a) (M.add c b) :=
  ⟨M.add_le_add (M.le_refl c) h.1, fun e => h.2 (M.add_left_cancel e)⟩

/-- Strict monotonicity of addition on the right in any `V^i` model. -/
theorem add_lt_add_right {i : ℕ} (M : ViModel.{u} i) {a b : M.Num} (h : M.lt a b) (c : M.Num) :
    M.lt (M.add a c) (M.add b c) :=
  ⟨M.add_le_add h.1 (M.le_refl c), fun e => h.2 (M.add_right_cancel e)⟩

/-- `0 · x = 0` in any `V^i` model. -/
@[simp, scoped grind =]
theorem zero_mul {i : ℕ} (M : ViModel.{u} i) (y : M.Num) : M.mul M.zero y = M.zero :=
  M.sigmaIB_ind (.eqNum (.mul .zero (.var .here)) .zero)
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB i) ScopedEnv.empty (M.b5 M.zero)
    (fun k (ih : M.mul M.zero k = M.zero) => (M.b6 M.zero k).trans ((M.b3 _).trans ih)) y

/-- `(x + 1) · y = x · y + y` in any `V^i` model. -/
theorem succ_mul {i : ℕ} (M : ViModel.{u} i) (x y : M.Num) :
    M.mul (M.add x M.one) y = M.add (M.mul x y) y :=
  M.sigmaIB_ind (.eqNum (.mul (.add (.var (.there .here)) .one) (.var .here))
      (.add (.mul (.var (.there .here)) (.var .here)) (.var .here)))
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB i) (ScopedEnv.cons x ScopedEnv.empty)
    ((M.b5 _).trans ((M.b3 M.zero).symm.trans (congrArg (M.add · M.zero) (M.b5 x).symm)))
    (fun k (ih : M.mul (M.add x M.one) k = M.add (M.mul x k) k) => by
      change M.mul (M.add x M.one) (M.add k M.one) = M.add (M.mul x (M.add k M.one)) (M.add k M.one)
      rw [M.b6, ih, M.b6, M.add_assoc, M.add_assoc, ← M.add_assoc k x M.one,
        M.add_comm k x, M.add_assoc x k M.one]) y

/-- Commutativity of multiplication in any `V^i` model. -/
theorem mul_comm {i : ℕ} (M : ViModel.{u} i) (x y : M.Num) : M.mul x y = M.mul y x :=
  M.op_comm_of_step .mul M.mul (fun _ _ _ => rfl) x y ((M.b5 x).trans (M.zero_mul x).symm)
    fun k ih => (M.b6 x k).trans ((congrArg (M.add · x) ih).trans (M.succ_mul k x).symm)

/-- `x · 1 = x` in any `V^i` model. -/
@[simp, scoped grind =]
theorem mul_one {i : ℕ} (M : ViModel.{u} i) (x : M.Num) : M.mul x M.one = x := by
  have h := M.b6 x M.zero
  rwa [M.zero_add, M.b5, M.zero_add] at h

/-- `1 · x = x` in any `V^i` model. -/
@[simp, scoped grind =]
theorem one_mul {i : ℕ} (M : ViModel.{u} i) (x : M.Num) : M.mul M.one x = x :=
  (M.mul_comm M.one x).trans (M.mul_one x)

/-- Left distributivity `x · (y + z) = x · y + x · z` in any `V^i` model. -/
theorem left_distrib {i : ℕ} (M : ViModel.{u} i) (x y z : M.Num) :
    M.mul x (M.add y z) = M.add (M.mul x y) (M.mul x z) :=
  M.sigmaIB_ind
    (.eqNum (.mul (.var (.there .here)) (.add (.var (.there (.there .here))) (.var .here)))
      (.add (.mul (.var (.there .here)) (.var (.there (.there .here))))
        (.mul (.var (.there .here)) (.var .here))))
    ((by trivial : BoundedFormula2.IsSigma0B _).toSigmaB i)
    (ScopedEnv.cons x (ScopedEnv.cons y ScopedEnv.empty))
    ((congrArg (M.mul x) (M.b3 y)).trans
      ((M.b3 _).symm.trans (congrArg (M.add (M.mul x y)) (M.b5 x).symm)))
    (fun k (ih : M.mul x (M.add y k) = M.add (M.mul x y) (M.mul x k)) => by
      change M.mul x (M.add y (M.add k M.one)) = M.add (M.mul x y) (M.mul x (M.add k M.one))
      rw [M.b4, M.b6, ih, M.b6, M.add_assoc]) z

/-- Right distributivity `(x + y) · z = x · z + y · z` in any `V^i` model. -/
theorem right_distrib {i : ℕ} (M : ViModel.{u} i) (x y z : M.Num) :
    M.mul (M.add x y) z = M.add (M.mul x z) (M.mul y z) := by
  rw [M.mul_comm, M.left_distrib, M.mul_comm z x, M.mul_comm z y]

/-- Associativity of multiplication in any `V^i` model. -/
theorem mul_assoc {i : ℕ} (M : ViModel.{u} i) (x y z : M.Num) :
    M.mul (M.mul x y) z = M.mul x (M.mul y z) :=
  M.op_assoc_of_step .mul M.mul (fun _ _ _ => rfl) x y z
    ((M.b5 _).trans ((M.b5 x).symm.trans (congrArg (M.mul x) (M.b5 y).symm)))
    fun k ih => by rw [M.b6, ih, M.b6, M.left_distrib]

/-- Multiplication is monotone in both arguments in any `V^i` model. -/
theorem mul_le_mul {i : ℕ} (M : ViModel.{u} i) {x₁ x₂ y₁ y₂ : M.Num}
    (hx : M.le x₁ x₂) (hy : M.le y₁ y₂) : M.le (M.mul x₁ y₁) (M.mul x₂ y₂) := by
  obtain ⟨d₁, hd₁⟩ := M.exists_add_eq_of_le hx
  obtain ⟨d₂, hd₂⟩ := M.exists_add_eq_of_le hy
  have hprod : M.add (M.mul x₁ y₁) (M.add (M.mul x₁ d₂) (M.mul d₁ y₂)) = M.mul x₂ y₂ := by
    rw [← hd₁, M.right_distrib, M.add_comm (M.mul d₁ y₂), ← M.add_assoc, ← M.left_distrib,
      M.add_comm y₁ d₂, hd₂]
  exact hprod ▸ M.b8 (M.mul x₁ y₁) _

/-- `Σᵢᴮ-MAX` holds in every `V^i` model ([CookNguyen2010], §6A Corollary 6.1). -/
theorem sigmaIB_max {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ)
    {y z₀ : M.Num} (hz₀ : M.le z₀ y) (h : φ.Realize M.toL2Interp (ScopedEnv.cons z₀ ρ)) :
    ∃ x : M.Num, M.le x y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons x ρ) ∧
      ∀ z : M.Num, M.lt x z → M.le z y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := by
  obtain ⟨X, hXlen, hXbit⟩ := M.comp φ hφ ρ (M.add y M.one)
  have hXz₀ : M.bit X z₀ := (hXbit z₀).mpr ⟨(M.b11 z₀ y).mp hz₀, h⟩
  have hlen0 : M.len X ≠ M.zero := fun h0 => M.not_lt_zero z₀ (h0 ▸ M.l1 X z₀ hXz₀)
  obtain ⟨m, _, hm⟩ := M.b12 hlen0
  have hmy : M.le m y := (M.b11 m y).mpr (M.lt_of_lt_of_le (hm ▸ M.lt_succ_self m) hXlen)
  refine ⟨m, hmy, ((hXbit m).mp (M.l2 X m hm)).2, fun z hmz hzy hφz => ?_⟩
  exact M.not_lt_of_le (hm ▸ M.succ_le_of_lt hmz)
    (M.l1 X z ((hXbit z).mpr ⟨(M.b11 z y).mp hzy, hφz⟩))

/-- `Σᵢᴮ-MIN` holds in every `V^i` model ([CookNguyen2010], §6A Corollary 6.1). -/
theorem sigmaIB_min {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ)
    {y : M.Num} (hy : φ.Realize M.toL2Interp (ScopedEnv.cons y ρ)) :
    ∃ x : M.Num, M.le x y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons x ρ) ∧
      ∀ z : M.Num, M.lt z x → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := by
  by_contra hno
  let rShift : ∀ {s : Sort2}, ScopedVar (.num :: Δ) s → ScopedVar (.num :: .num :: Δ) s
    | _, .here => .here
    | _, .there v => .there (.there v)
  let ψ : BoundedFormula2 (.num :: Δ) := .bAllNum (.var .here) (.not (φ.ren rShift))
  have hψ_real : ∀ k : M.Num, ψ.Realize M.toL2Interp (ScopedEnv.cons k ρ) ↔
      ∀ z : M.Num, M.lt z k → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := fun k => by
    simp only [ψ, BoundedFormula2.Realize, BoundedFormula2.realize_ren, L2NumTerm.eval2,
      env_cons_num_here]
    refine forall_congr' fun z => imp_congr_right fun _ => not_congr ?_
    rw [BoundedFormula2.envPull_eq rShift (ScopedEnv.cons z ρ) fun v => by cases v <;> rfl]
  have hall := M.piIB_ind ψ (hφ.ren rShift) ρ
    ((hψ_real M.zero).mpr fun z hz => absurd hz (M.not_lt_zero z))
    (fun k ih => (hψ_real (M.add k M.one)).mpr fun z hz hφz => by
      have ih' := (hψ_real k).mp ih
      by_cases heq : z = k
      · subst heq
        exact hno ⟨z, M.not_lt_iff_le.mp fun hyz => ih' y hyz hy, hφz, ih'⟩
      · exact ih' z ⟨M.le_of_lt_succ hz, heq⟩ hφz) (M.add y M.one)
  exact (hψ_real (M.add y M.one)).mp hall y (M.lt_succ_self y) hy

/-- Every `V^i` model has a unique empty string `∅` of length `0`. -/
theorem exists_emptyStr {i : ℕ} (M : ViModel.{u} i) :
    ∃ E : M.Str, M.len E = M.zero ∧ ∀ z : M.Num, ¬ M.bit E z := by
  obtain ⟨E, hlen, hbit⟩ := M.comp0 (.not (.eqNum .zero .zero)) (by trivial) ScopedEnv.empty M.zero
  exact ⟨E, M.eq_zero_of_le_zero hlen, fun z h => M.not_lt_zero z ((hbit z).mp h).1⟩

/-- Every `V^i` model has the all-ones string of length `y`. -/
theorem exists_fullStr {i : ℕ} (M : ViModel.{u} i) (y : M.Num) :
    ∃ F : M.Str, M.len F = y ∧ ∀ z : M.Num, M.bit F z ↔ M.lt z y := by
  obtain ⟨F, hlen, hbit⟩ := M.comp0 (.eqNum .zero .zero) (by trivial) ScopedEnv.empty y
  have hFbit : ∀ z : M.Num, M.bit F z ↔ M.lt z y := fun z => by
    rw [hbit z]
    exact ⟨(·.1), fun hz => ⟨hz, rfl⟩⟩
  refine ⟨F, M.b7 _ _ hlen (M.not_lt_iff_le.mp fun hlt => ?_), hFbit⟩
  have hy0 : y ≠ M.zero := fun h => M.not_lt_zero (M.len F) (h ▸ hlt)
  obtain ⟨p, _, hp⟩ := M.b12 hy0
  exact M.not_lt_of_le (M.le_of_lt_succ (hp.symm ▸ hlt))
    (M.l1 F p ((hFbit p).mpr (hp ▸ M.lt_succ_self p)))

/-- Transitivity of `strLt` in any `V^i` model. -/
theorem strLt_trans {i : ℕ} (M : ViModel.{u} i) {X Y Z : M.Str}
    (hxy : M.strLt X Y) (hyz : M.strLt Y Z) : M.strLt X Z := by
  rcases hxy with ⟨m₁, hnx₁, hy₁, hhi₁⟩
  rcases hyz with ⟨m₂, hny₂, hz₂, hhi₂⟩
  by_cases h12 : M.lt m₁ m₂
  · exact ⟨m₂, fun hx₂ => hny₂ ((hhi₁ m₂ h12).mp hx₂), hz₂,
      fun j hj => (hhi₁ j (M.lt_trans h12 hj)).trans (hhi₂ j hj)⟩
  · by_cases heq : m₁ = m₂
    · exact absurd (heq ▸ hy₁) hny₂
    · have h21 : M.lt m₂ m₁ := ⟨M.not_lt_iff_le.mp h12, Ne.symm heq⟩
      exact ⟨m₁, hnx₁, (hhi₂ m₁ h21).mp hy₁,
        fun j hj => (hhi₁ j hj).trans (hhi₂ j (M.lt_trans h21 hj))⟩

/-- Transitivity of `strLe` in any `V^i` model. -/
theorem strLe_trans {i : ℕ} (M : ViModel.{u} i) {X Y Z : M.Str}
    (hxy : M.strLe X Y) (hyz : M.strLe Y Z) : M.strLe X Z :=
  hxy.elim (· ▸ hyz) fun h1 => hyz.elim (· ▸ Or.inr h1) fun h2 => Or.inr (M.strLt_trans h1 h2)

/-- Trichotomy of `strLt` in any `V^i` model. -/
theorem strLt_trichotomy {i : ℕ} (M : ViModel.{u} i) (X Y : M.Str) :
    X = Y ∨ M.strLt X Y ∨ M.strLt Y X := by
  by_cases hxy : X = Y
  · exact Or.inl hxy
  · have hdiff : ∃ z, ¬ (M.bit X z ↔ M.bit Y z) := by
      by_contra hall
      exact hxy (M.str_ext fun z => Classical.byContradiction fun h => hall ⟨z, h⟩)
    obtain ⟨z₀, hz₀⟩ := hdiff
    let b := M.add (M.len X) (M.len Y)
    have hz₀_le : M.le z₀ b := by
      by_cases hX : M.bit X z₀
      · exact M.le_trans (M.l1 X z₀ hX).1 (M.b8 _ _)
      · have hY : M.bit Y z₀ := Classical.byContradiction fun hnY =>
          hz₀ ⟨(absurd · hX), (absurd · hnY)⟩
        exact M.le_trans (M.l1 Y z₀ hY).1 (M.le_add_left _ _)
    let φ : BoundedFormula2 [.num, .str, .str] :=
      .not (.iff (.bit (.there .here) (.var .here)) (.bit (.there (.there .here)) (.var .here)))
    let ρ : Env M.Num M.Str [.str, .str] := ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty)
    have hφ : ∀ z : M.Num, φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) ↔
        ¬ (M.bit X z ↔ M.bit Y z) := fun _ => by
      simp only [φ, ρ, BoundedFormula2.Realize, BoundedFormula2.realize_iff, L2NumTerm.eval2,
        env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there]
    obtain ⟨m, _, hdm, hmax⟩ := M.sigmaIB_max φ ((by trivial : φ.IsSigma0B).toSigmaB i)
      ρ hz₀_le ((hφ z₀).mpr hz₀)
    have hhi : ∀ j, M.lt m j → (M.bit X j ↔ M.bit Y j) := fun j hj => by
      rcases M.b10 j b with hjb | hbj
      · exact Classical.not_not.mp ((hφ j).not.mp (hmax j hj hjb))
      · exact ⟨fun hX => absurd (M.l1 X j hX) (M.not_lt_of_le (M.le_trans (M.b8 _ _) hbj)),
          fun hY => absurd (M.l1 Y j hY) (M.not_lt_of_le (M.le_trans (M.le_add_left _ _) hbj))⟩
    have hne := (hφ m).mp hdm
    by_cases hXm : M.bit X m
    · exact Or.inr (Or.inr ⟨m, fun hYm => hne ⟨fun _ => hYm, fun _ => hXm⟩, hXm,
        fun j hj => (hhi j hj).symm⟩)
    · exact Or.inr (Or.inl ⟨m, hXm, Classical.byContradiction fun hnYm =>
        hne ⟨(absurd · hXm), (absurd · hnYm)⟩, hhi⟩)

/-- Totality of `strLe` in any `V^i` model ([CookNguyen2010], §8C Exercise 8.40(a)). -/
theorem strLe_total {i : ℕ} (M : ViModel.{u} i) (X Y : M.Str) : M.strLe X Y ∨ M.strLe Y X :=
  (M.strLt_trichotomy X Y).elim (fun h => Or.inl (Or.inl h))
    fun h => h.elim (fun hxy => Or.inl (Or.inr hxy)) (fun hyx => Or.inr (Or.inr hyx))

/-- `strLe X Y ↔ ¬ strLt Y X` in any `V^i` model. -/
theorem strLe_iff_not_strLt {i : ℕ} (M : ViModel.{u} i) {X Y : M.Str} :
    M.strLe X Y ↔ ¬ M.strLt Y X :=
  ⟨fun h hlt => h.elim (fun e => M.strLt_irrefl _ (e ▸ hlt)) (M.strLt_asymm · hlt),
    fun h => (M.strLt_trichotomy X Y).elim Or.inl fun h' => h'.elim Or.inr (absurd · h)⟩

/-- `X ≤ Y → |X| ≤ |Y|` in any `V^i` model. -/
theorem len_le_of_strLe {i : ℕ} (M : ViModel.{u} i) {X Y : M.Str} (h : M.strLe X Y) :
    M.le (M.len X) (M.len Y) := by
  rcases h with rfl | ⟨m, _, hy, hhi⟩
  · exact M.le_refl _
  · refine M.not_lt_iff_le.mp fun hlt => ?_
    have hX0 : M.len X ≠ M.zero := fun h0 => M.not_lt_zero (M.len Y) (h0 ▸ hlt)
    obtain ⟨p, _, hp⟩ := M.b12 hX0
    have hnotY : ¬ M.bit Y p := fun hY =>
      M.not_lt_of_le (M.le_of_lt_succ (hp.symm ▸ hlt)) (M.l1 Y p hY)
    exact hnotY ((hhi p (M.lt_of_lt_of_le (M.l1 Y m hy)
      (M.le_of_lt_succ (hp.symm ▸ hlt)))).mp (M.l2 X p hp))
scoped grind_pattern len_le_of_strLe => M.strLe X Y

/-- `Σ₀ᴮ` formula expressing `X < Y` in context `[.str, .str]`. -/
def strLt2 : BoundedFormula2 [.str, .str] :=
  .bExNum (.add (.len .here) (.len (.there .here)))
    (.and (.and (.not (.bit (.there .here) (.var .here)))
        (.bit (.there (.there .here)) (.var .here)))
      (.bAllNum (.add (.len (.there .here)) (.len (.there (.there .here))))
        (.imp (.ltNum (.var (.there .here)) (.var .here))
          (.iff (.bit (.there (.there .here)) (.var .here))
            (.bit (.there (.there (.there .here))) (.var .here))))))

/-- `Σ₀ᴮ` formula expressing `X ≤ Y` in context `[.str, .str]`. -/
def strLe2 : BoundedFormula2 [.str, .str] :=
  .or (.eqStr .here (.there .here)) strLt2

/-- `strLt2` is `Σ₀ᴮ`. -/
theorem strLt2_isSigma0B : strLt2.IsSigma0B := by trivial

/-- `strLe2` is `Σ₀ᴮ`. -/
theorem strLe2_isSigma0B : strLe2.IsSigma0B := by trivial

/-- Satisfaction of `strLt2` coincides with `M.strLt` in every `V^i` model. -/
@[simp]
theorem realize_strLt2 {i : ℕ} (M : ViModel.{u} i) (A B : M.Str) :
    strLt2.Realize M.toL2Interp (ScopedEnv.cons A (ScopedEnv.cons B ScopedEnv.empty)) ↔
      M.strLt A B := by
  simp only [strLt2, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    BoundedFormula2.realize_iff, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
    env_cons_str_here, env_cons_str_there]
  constructor
  · rintro ⟨m, _, ⟨hnA, hB⟩, hhi⟩
    refine ⟨m, hnA, hB, fun j hj => ?_⟩
    rcases M.b10 (M.add (M.len A) (M.len B)) j with hge | hle
    · exact ⟨fun h => absurd (M.l1 A j h) (M.not_lt_of_le (M.le_trans (M.b8 _ _) hge)),
        fun h => absurd (M.l1 B j h) (M.not_lt_of_le (M.le_trans (M.le_add_left _ _) hge))⟩
    · by_cases heq : j = M.add (M.len A) (M.len B)
      · exact ⟨fun h => absurd (M.l1 A j h) (M.not_lt_of_le (heq ▸ M.b8 _ _)),
          fun h => absurd (M.l1 B j h) (M.not_lt_of_le (heq ▸ M.le_add_left _ _))⟩
      · exact hhi j ⟨hle, heq⟩ hj
  · rintro ⟨m, hnA, hB, hhi⟩
    exact ⟨m, M.lt_of_lt_of_le (M.l1 B m hB) (M.le_add_left _ _), ⟨hnA, hB⟩, fun j _ hj => hhi j hj⟩

/-- Satisfaction of `strLe2` coincides with `M.strLe` in every `V^i` model. -/
@[simp]
theorem realize_strLe2 {i : ℕ} (M : ViModel.{u} i) (A B : M.Str) :
    strLe2.Realize M.toL2Interp (ScopedEnv.cons A (ScopedEnv.cons B ScopedEnv.empty)) ↔
      M.strLe A B := by
  simp only [strLe2, BoundedFormula2.Realize, M.realize_strLt2, L2Interp.strLe,
    env_cons_str_here, env_cons_str_there]
  exact Iff.rfl

end ViModel

/-! ### 5. Standard `(ℕ, ℕ)` Consistency Models and Boundary Witness -/

/-- Standard `(ℕ, ℕ)` model of `2-BASIC`, projecting from `standardVPVModel`. -/
@[expose] noncomputable def standardTwoBasicModel : TwoBasicModel.{0} :=
  standardVPVModel.toTwoBasicModel

private theorem standardViModel_comp {Δ : List Sort2} (φ : BoundedFormula2 (.num :: Δ))
    (ρ : Env standardTwoBasicModel.Num standardTwoBasicModel.Str Δ)
    (y : standardTwoBasicModel.Num) :
    ∃ X : standardTwoBasicModel.Str,
      standardTwoBasicModel.le (standardTwoBasicModel.len X) y ∧
      ∀ z : standardTwoBasicModel.Num, standardTwoBasicModel.bit X z ↔
        standardTwoBasicModel.lt z y ∧
          φ.Realize standardTwoBasicModel.toL2Interp (ScopedEnv.cons z ρ) := by
  classical
  change ∃ X : ℕ, X.size ≤ y ∧ ∀ z : ℕ, X.testBit z = true ↔ (z ≤ y ∧ z ≠ y) ∧
    φ.Realize standardTwoBasicModel.toL2Interp (ScopedEnv.cons z ρ)
  induction y with
  | zero => exact ⟨0, by simp, fun z => by simp⟩
  | succ k ih =>
    obtain ⟨X, hXlen, hXbit⟩ := ih
    have hXlt : X < 2 ^ k := Nat.size_le.mp hXlen
    by_cases hk : φ.Realize standardTwoBasicModel.toL2Interp (ScopedEnv.cons k ρ)
    · refine ⟨X ||| (1 <<< k), ?_, fun (z : ℕ) => ?_⟩
      · refine Nat.size_le.mpr ?_
        have h1 : (1 <<< k) < 2 ^ (k + 1) := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.pow_succ]
          omega
        have h2 : 2 ^ k < 2 ^ (k + 1) := by
          rw [Nat.pow_succ]
          omega
        exact Nat.or_lt_two_pow (Nat.lt_trans hXlt h2) h1
      · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
        by_cases hzk : z = k
        · subst hzk
          simp [hk]
        · have hne : ¬ (k ≤ z ∧ z - k = 0) := by omega
          simp only [hne, or_false, hXbit z]
          exact and_congr_left fun _ => by omega
    · refine ⟨X, Nat.le_succ_of_le hXlen, fun (z : ℕ) => ?_⟩
      rw [hXbit z]
      exact ⟨fun ⟨⟨hle, hne⟩, hP⟩ => ⟨⟨by omega, by omega⟩, hP⟩, fun ⟨⟨hle, hne⟩, hP⟩ =>
        have hzk : z ≠ k := fun e => hk (e ▸ hP)
        ⟨⟨by omega, hzk⟩, hP⟩⟩

/-- Standard `(ℕ, ℕ)` model of `V^i` for every `i : ℕ`. -/
@[expose] noncomputable def standardViModel (i : ℕ) : ViModel.{0} i where
  toTwoBasicModel := standardTwoBasicModel
  comp := fun φ _ ρ y => by exact standardViModel_comp φ ρ y

/-- `TwoBasicModel` is consistent (non-empty). -/
noncomputable instance : Nonempty TwoBasicModel.{0} := ⟨standardTwoBasicModel⟩

/-- `ViModel i` is consistent (non-empty) for every `i : ℕ`. -/
noncomputable instance (i : ℕ) : Nonempty (ViModel.{0} i) := ⟨standardViModel i⟩

private example (i : ℕ) :
    (standardViModel i).Num = ℕ ∧
      (standardViModel i).toTwoBasicModel = standardTwoBasicModel :=
  ⟨rfl, rfl⟩

-- Failing boundary witness: 2-BASIC alone does not entail Σ₀ᴮ-COMP (only the empty string exists).
private def unitStrTwoBasicModel : TwoBasicModel.{0} where
  Num := ℕ
  Str := Unit
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  le := (· ≤ ·)
  len _ := 0
  bit _ _ := False
  b1 x := by omega
  b2 x y h := by omega
  b3 x := Nat.add_zero x
  b4 x y := by omega
  b5 x := Nat.mul_zero x
  b6 x y := by simp [Nat.mul_succ]
  b7 x y h1 h2 := Nat.le_antisymm h1 h2
  b8 x y := Nat.le_add_right x y
  b9 x := Nat.zero_le x
  b10 x y := Nat.le_total x y
  b11 x y := by
    change x ≤ y ↔ x ≤ y + 1 ∧ x ≠ y + 1
    omega
  b12 {x} hx := ⟨x - 1, by omega, by omega⟩
  l1 _ _ h := False.elim h
  l2 _ y h := absurd h (by omega)
  se _ _ _ _ := Subsingleton.elim _ _

private example : ¬ ∃ X : unitStrTwoBasicModel.Str,
    unitStrTwoBasicModel.le (unitStrTwoBasicModel.len X) (1 : ℕ) ∧
    ∀ z : ℕ, unitStrTwoBasicModel.bit X z ↔
      unitStrTwoBasicModel.lt z (1 : ℕ) ∧
        (BoundedFormula2.eqNum .zero .zero).Realize unitStrTwoBasicModel.toL2Interp
          (ScopedEnv.cons z ScopedEnv.empty :
            Env unitStrTwoBasicModel.Num unitStrTwoBasicModel.Str [.num]) := by
  rintro ⟨_, _, hbit⟩
  exact (hbit (0 : ℕ)).mpr ⟨⟨Nat.zero_le 1, Nat.zero_ne_one⟩, rfl⟩

end Cslib.Logic.BoundedArithmetic
