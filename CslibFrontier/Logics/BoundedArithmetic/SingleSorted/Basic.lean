/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.ModelTheory.Complexity
import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Basic
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Tactic.FinCases

/-!
# Single-Sorted Bounded Arithmetic (`L_{S_2}`, `BASIC`, `S^i_2`, `T^i_2`)

Buss's single-sorted language `L_{S_2}` (`ls2Lang`, relativized `ls2RelLang R`), syntactic
bounded formula hierarchy (`HasBoundedRank`, `IsSharplyBounded`, `IsSigmaB`, `IsPiB`,
`IsBoundedFormula`), Buss's 32 open `BASIC` axioms (`basicTheory`, proved universal via
`isUniversal_basicRelTheory`), theories `S^i_2`, `T^i_2`, `LIND`, `LMAX`, standard `ℕ`
models, and model-theoretic bootstrapping (`S^i_2 <-> LIND`, `S^i_2 <= T^i_2 <= S^{i+1}_2`,
`T^i_2 |- Pi^b_i-IND`, `S^i_2 |- LMAX`). Locators follow S. R. Buss (1986, 228-page OCR PDF)
and [CookNguyen2010] (Sept. 3, 2008 draft).

## Main definitions & results

* `ls2RelLang`, `ls2Lang`, `HasBoundedRank`, `IsSharplyBounded`, `IsSigmaB`, `IsPiB`,
  `IsBoundedFormula`, `basicAxiom`, `basicRelTheory`, `basicTheory`, `s2RelTheory`, `s2Theory`,
  `t2RelTheory`, `t2Theory`, `lindRelTheory`, `lmaxRelTheory`, `natLS2RelStructure`,
  `natLS2Structure`.
* `isUniversal_basicRelTheory`, `nat_models_basicTheory`, `nat_models_s2Theory`,
  `nat_models_t2Theory`, `s2Rel_models_lind`, `lindRel_models_pind`, `pind_iff_lind`,
  `t2Rel_models_s2Rel`, `s2Rel_succ_models_t2Rel`, `t2Rel_models_piB_ind`,
  `s2Rel_models_lmax`.

## References

* S. R. Buss, *Bounded Arithmetic* (1986), §2.1-§2.4; [S. Cook and P. Nguyen, *Logical
  Foundations of Proof Complexity*][CookNguyen2010] (Sept. 3, 2008 draft), §8H.1;
  E. Jeřábek, *Approximate Counting in Bounded Arithmetic* (2007), §1-§2;
  E. Jeřábek, *Approximate Counting by Hashing in Bounded Arithmetic* (2009), p. 3.
* Direct repository dependencies and references:
  * Davide Paglieri, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/FirstOrder/KPTWitnessing/Basic.lean`, commit
    `f197661dc778dafa5ab2855a0bc4eadedcb23d06` (reused read-only for `isUniversal_closeAll`).
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
    `cc40325c6eb885d36fc476337a7fc609326ccc66` (reference for bounded-arithmetic conventions).
-/

namespace Cslib.Logic.BoundedArithmetic.SingleSorted

open FirstOrder Language Cslib.Logic.FO

public section

/-! ### 1. Language `L_{S_2}`, Relativization, Terms, and Semantics -/

/-- Function symbols of Buss's single-sorted language `L_{S_2}` (Buss 1986, §2.1). -/
inductive LS2Func : ℕ → Type
  | zero : LS2Func 0 | succ : LS2Func 1 | add : LS2Func 2 | mul : LS2Func 2
  | half : LS2Func 1 | len : LS2Func 1 | smash : LS2Func 2
/-- Relation symbols of relativized `L_{S_2}(R)`: binary order `≤` plus oracle relations `R`. -/
inductive LS2Rel (R : ℕ → Type) : ℕ → Type
  | le : LS2Rel R 2 | oracle {n : ℕ} : R n → LS2Rel R n
/-- Relativized single-sorted bounded arithmetic language `L_{S_2}(R)` (Buss 1986, §2.1). -/
@[expose] def ls2RelLang (R : ℕ → Type) : Language.{0, 0} := ⟨LS2Func, LS2Rel R⟩
/-- Unrelativized single-sorted language `L_{S_2}` (Buss 1986, §2.1). -/
abbrev ls2Lang : Language.{0, 0} := ls2RelLang (fun _ => PEmpty)

section TermCombinators
variable {R : ℕ → Type} {α : Type}
/-- Constant term `0`. -/
@[expose] def ls2Zero : (ls2RelLang R).Term α := Term.func LS2Func.zero Fin.elim0
/-- Successor term `S(t)`. -/
@[expose] def ls2Succ (t : (ls2RelLang R).Term α) : (ls2RelLang R).Term α := Term.func .succ ![t]
/-- Addition term `t₁ + t₂`. -/
@[expose] def ls2Add (t₁ t₂ : (ls2RelLang R).Term α) : (ls2RelLang R).Term α :=
  Term.func .add ![t₁, t₂]
/-- Multiplication term `t₁ · t₂`. -/
@[expose] def ls2Mul (t₁ t₂ : (ls2RelLang R).Term α) : (ls2RelLang R).Term α :=
  Term.func .mul ![t₁, t₂]
/-- Halving term `⌊t / 2⌋`. -/
@[expose] def ls2Half (t : (ls2RelLang R).Term α) : (ls2RelLang R).Term α := Term.func .half ![t]
/-- Binary length term `|t|`. -/
@[expose] def ls2Len (t : (ls2RelLang R).Term α) : (ls2RelLang R).Term α := Term.func .len ![t]
/-- Smash term `t₁ # t₂`. -/
@[expose] def ls2Smash (t₁ t₂ : (ls2RelLang R).Term α) : (ls2RelLang R).Term α :=
  Term.func .smash ![t₁, t₂]
/-- Atomic bounded-formula inequality `t₁ ≤ t₂`. -/
@[expose] def ls2LeBD {n : ℕ} (t₁ t₂ : (ls2RelLang R).Term (α ⊕ Fin n)) :
    (ls2RelLang R).BoundedFormula α n :=
  BoundedFormula.rel (LS2Rel.le : (ls2RelLang R).Relations 2) ![t₁, t₂]
/-- Atomic formula `t₁ ≤ t₂`. -/
@[expose] def ls2Le (t₁ t₂ : (ls2RelLang R).Term α) : (ls2RelLang R).Formula α :=
  Relations.formula (LS2Rel.le : (ls2RelLang R).Relations 2) ![t₁, t₂]
/-- Bounded universal quantifier `∀ x ≤ t, φ`. -/
@[expose] def ls2BAll {n : ℕ} (t : (ls2RelLang R).Term (α ⊕ Fin n))
    (φ : (ls2RelLang R).BoundedFormula α (n + 1)) : (ls2RelLang R).BoundedFormula α n :=
  ∀' (ls2LeBD (Term.var (Sum.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ)
/-- Bounded existential quantifier `∃ x ≤ t, φ := ¬∀ x ≤ t, ¬φ`. -/
@[expose] def ls2BEx {n : ℕ} (t : (ls2RelLang R).Term (α ⊕ Fin n))
    (φ : (ls2RelLang R).BoundedFormula α (n + 1)) : (ls2RelLang R).BoundedFormula α n :=
  ∼(ls2BAll t (∼φ))
/-- Sharply bounded universal quantifier `∀ x ≤ |t|, φ`. -/
abbrev ls2SBAll {n : ℕ} (t : (ls2RelLang R).Term (α ⊕ Fin n))
    (φ : (ls2RelLang R).BoundedFormula α (n + 1)) := ls2BAll (ls2Len t) φ
/-- Sharply bounded existential quantifier `∃ x ≤ |t|, φ`. -/
abbrev ls2SBEx {n : ℕ} (t : (ls2RelLang R).Term (α ⊕ Fin n))
    (φ : (ls2RelLang R).BoundedFormula α (n + 1)) := ls2BEx (ls2Len t) φ
end TermCombinators

private lemma snoc_zero {α : Type*} {n} (xs : Fin (n + 1) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 0 = xs 0 := by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
private lemma snoc_one {α : Type*} {n} (xs : Fin (n + 2) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 1 = xs 1 := by rw [← Fin.castSucc_one, Fin.snoc_castSucc]

section StructureOps
variable {R : ℕ → Type} {M : Type*} [(ls2RelLang R).Structure M]
/-- Semantic `0`. -/
@[expose] def zVal : M := Structure.funMap (L := ls2RelLang R) LS2Func.zero Fin.elim0
/-- Semantic `S(x)`. -/
@[expose] def sVal (x : M) : M := Structure.funMap (L := ls2RelLang R) LS2Func.succ ![x]
/-- Semantic `x + y`. -/
@[expose] def addVal (x y : M) : M := Structure.funMap (L := ls2RelLang R) LS2Func.add ![x, y]
/-- Semantic `x · y`. -/
@[expose] def mulVal (x y : M) : M := Structure.funMap (L := ls2RelLang R) LS2Func.mul ![x, y]
/-- Semantic `⌊x / 2⌋`. -/
@[expose] def halfVal (x : M) : M := Structure.funMap (L := ls2RelLang R) LS2Func.half ![x]
/-- Semantic `|x|`. -/
@[expose] def lenVal (x : M) : M := Structure.funMap (L := ls2RelLang R) LS2Func.len ![x]
/-- Semantic `x # y`. -/
@[expose] def smashVal (x y : M) : M := Structure.funMap (L := ls2RelLang R) LS2Func.smash ![x, y]
/-- Semantic `x ≤ y`. -/
@[expose] def leRel (x y : M) : Prop :=
  Structure.RelMap (L := ls2RelLang R) (LS2Rel.le : (ls2RelLang R).Relations 2) ![x, y]
/-- Semantic `x < y := x ≤ y ∧ x ≠ y`. -/
@[expose] def ltRel (x y : M) : Prop := leRel (R := R) x y ∧ x ≠ y
variable {α : Type} (v : α → M) (t t₁ t₂ : (ls2RelLang R).Term α)
/-- Realization of `ls2Zero`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Zero :
    (ls2Zero (R := R) : (ls2RelLang R).Term α).realize v = zVal (R := R) :=
  congrArg (Structure.funMap (L := ls2RelLang R) LS2Func.zero) (Subsingleton.elim _ _)
/-- Realization of `ls2Succ`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Succ :
    (ls2Succ t).realize v = sVal (R := R) (t.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl)
/-- Realization of `ls2Add`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Add :
    (ls2Add t₁ t₂).realize v = addVal (R := R) (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
/-- Realization of `ls2Mul`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Mul :
    (ls2Mul t₁ t₂).realize v = mulVal (R := R) (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
/-- Realization of `ls2Half`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Half :
    (ls2Half t).realize v = halfVal (R := R) (t.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl)
/-- Realization of `ls2Len`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Len :
    (ls2Len t).realize v = lenVal (R := R) (t.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl)
/-- Realization of `ls2Smash`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Smash :
    (ls2Smash t₁ t₂).realize v = smashVal (R := R) (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
/-- Realization of atomic formula `ls2Le`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2Le :
    (ls2Le t₁ t₂).Realize v ↔ leRel (R := R) (t₁.realize v) (t₂.realize v) :=
  Formula.realize_rel.trans (iff_of_eq (congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)))
/-- Realization of bounded-formula inequality `ls2LeBD`. -/
@[simp, scoped grind =, fo_realize] theorem realize_ls2LeBD {n : ℕ} (xs : Fin n → M)
    (u₁ u₂ : (ls2RelLang R).Term (α ⊕ Fin n)) : (ls2LeBD u₁ u₂).Realize v xs ↔
      leRel (R := R) (u₁.realize (Sum.elim v xs)) (u₂.realize (Sum.elim v xs)) :=
  BoundedFormula.realize_rel.trans
    (iff_of_eq (congrArg _ (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)))
/-- Realization of bounded universal quantifier `ls2BAll`. -/
@[simp, fo_realize] theorem realize_ls2BAll {n : ℕ} (u : (ls2RelLang R).Term (α ⊕ Fin n))
    (φ : (ls2RelLang R).BoundedFormula α (n + 1)) (xs : Fin n → M) : (ls2BAll u φ).Realize v xs ↔
      ∀ a : M, leRel (R := R) a (u.realize (Sum.elim v xs)) → φ.Realize v (Fin.snoc xs a) := by
  have hr (a : M) : (u.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs a)) =
      u.realize (Sum.elim v xs) := Term.realize_relabel.trans
    (congrArg u.realize (funext fun | .inl _ => rfl | .inr _ => by simp [Fin.snoc_castSucc]))
  simp only [ls2BAll, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ls2LeBD,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, hr]
/-- Realization of bounded existential quantifier `ls2BEx`. -/
@[simp, fo_realize] theorem realize_ls2BEx {n : ℕ} (u : (ls2RelLang R).Term (α ⊕ Fin n))
    (φ : (ls2RelLang R).BoundedFormula α (n + 1)) (xs : Fin n → M) : (ls2BEx u φ).Realize v xs ↔
      ∃ a : M, leRel (R := R) a (u.realize (Sum.elim v xs)) ∧ φ.Realize v (Fin.snoc xs a) := by
  simp only [ls2BEx, BoundedFormula.realize_not, realize_ls2BAll, not_forall, not_not, exists_prop]
end StructureOps

/-- Standard `ℕ` structure for `L_{S_2}(R)` given oracle interpretations `oracleInterp`. -/
@[expose, instance_reducible] def natLS2RelStructure {R : ℕ → Type}
    (oracleInterp : ∀ {n : ℕ}, R n → (Fin n → ℕ) → Prop) : (ls2RelLang R).Structure ℕ where
  funMap
    | .zero, _ => 0 | .succ, v => v 0 + 1 | .add, v => v 0 + v 1 | .mul, v => v 0 * v 1
    | .half, v => v 0 / 2 | .len, v => (v 0).size | .smash, v => 2 ^ ((v 0).size * (v 1).size)
  RelMap | .le, v => v 0 ≤ v 1 | .oracle r, v => oracleInterp r v
/-- Standard `ℕ` structure for unrelativized `L_{S_2}`. -/
@[expose, instance_reducible] def natLS2Structure : ls2Lang.Structure ℕ :=
  natLS2RelStructure (fun {_} e => PEmpty.elim e)

/-! ### 2. Syntactic Bounded Formula Hierarchy (`Σ^b_0`, `Σ^b_i`, `Π^b_i`) -/

/-- Quantifier-alternation rank `HasBoundedRank R s i φ` (`s = true`: `Σ^b_i`, `s = false`: `Π^b_i`;
Buss 1986, §2.1; Jeřábek 2009, p. 3). -/
inductive HasBoundedRank (R : ℕ → Type) :
    Bool → ℕ → {α : Type} → {n : ℕ} → (ls2RelLang R).BoundedFormula α n → Prop
  | falsum {s i α n} : HasBoundedRank R s i (⊥ : (ls2RelLang R).BoundedFormula α n)
  | equal {s i α n} (t₁ t₂ : (ls2RelLang R).Term (α ⊕ Fin n)) : HasBoundedRank R s i (t₁.bdEqual t₂)
  | rel {s i α n l} (r : (ls2RelLang R).Relations l)
      (ts : Fin l → (ls2RelLang R).Term (α ⊕ Fin n)) :
      HasBoundedRank R s i (BoundedFormula.rel r ts)
  | imp {s i α n} {φ ψ : (ls2RelLang R).BoundedFormula α n} :
      HasBoundedRank R (!s) i φ → HasBoundedRank R s i ψ → HasBoundedRank R s i (φ ⟹ ψ)
  | sbAll {s i α n} (t : (ls2RelLang R).Term (α ⊕ Fin n))
      {φ : (ls2RelLang R).BoundedFormula α (n + 1)} :
      HasBoundedRank R s i φ → HasBoundedRank R s i (ls2SBAll t φ)
  | bAll {i α n} (t : (ls2RelLang R).Term (α ⊕ Fin n))
      {φ : (ls2RelLang R).BoundedFormula α (n + 1)} :
      HasBoundedRank R false (i + 1) φ → HasBoundedRank R false (i + 1) (ls2BAll t φ)
  | of_flip {s i α n} {φ : (ls2RelLang R).BoundedFormula α n} :
      HasBoundedRank R (!s) i φ → HasBoundedRank R s (i + 1) φ
  | of_succ {s i α n} {φ : (ls2RelLang R).BoundedFormula α n} :
      HasBoundedRank R s i φ → HasBoundedRank R s (i + 1) φ
/-- `IsSigmaB i φ`: `φ` is a `Σ^b_i(R)` formula (Buss 1986, §2.1). -/
abbrev IsSigmaB {R : ℕ → Type} (i : ℕ) {α : Type} {n : ℕ}
    (φ : (ls2RelLang R).BoundedFormula α n) := HasBoundedRank R true i φ
/-- `IsPiB i φ`: `φ` is a `Π^b_i(R)` formula (Buss 1986, §2.1). -/
abbrev IsPiB {R : ℕ → Type} (i : ℕ) {α : Type} {n : ℕ}
    (φ : (ls2RelLang R).BoundedFormula α n) := HasBoundedRank R false i φ
/-- `IsSharplyBounded φ`: `φ` is sharply bounded (`Σ^b_0 = Π^b_0`; Buss 1986, §2.1). -/
abbrev IsSharplyBounded {R : ℕ → Type} {α : Type} {n : ℕ}
    (φ : (ls2RelLang R).BoundedFormula α n) := HasBoundedRank R true 0 φ
/-- `IsBoundedFormula φ`: `φ` lies in `⋃_i Σ^b_i`. -/
abbrev IsBoundedFormula {R : ℕ → Type} {α : Type} {n : ℕ}
    (φ : (ls2RelLang R).BoundedFormula α n) := ∃ i : ℕ, IsSigmaB i φ

namespace HasBoundedRank
variable {R : ℕ → Type} {s : Bool} {i j m n : ℕ} {α β : Type}
/-- Negation flips polarity in `HasBoundedRank`. -/
theorem not {φ : (ls2RelLang R).BoundedFormula α n} (h : HasBoundedRank R (!s) i φ) :
    HasBoundedRank R s i (∼φ) := .imp h .falsum
/-- Closure under sharply bounded existential quantification. -/
theorem sbEx (t : (ls2RelLang R).Term (α ⊕ Fin n)) {φ : (ls2RelLang R).BoundedFormula α (n + 1)}
    (h : HasBoundedRank R s i φ) : HasBoundedRank R s i (ls2SBEx t φ) :=
  .not (.sbAll t (.not (by simpa only [Bool.not_not] using h)))
/-- Closure of `Σ^b_{i+1}` under bounded existential quantification. -/
theorem bEx (t : (ls2RelLang R).Term (α ⊕ Fin n)) {φ : (ls2RelLang R).BoundedFormula α (n + 1)}
    (h : HasBoundedRank R true (i + 1) φ) : HasBoundedRank R true (i + 1) (ls2BEx t φ) :=
  .not (.bAll t (.not h))
/-- Closure under conjunction. -/
theorem inf {φ ψ : (ls2RelLang R).BoundedFormula α n} (hφ : HasBoundedRank R s i φ)
    (hψ : HasBoundedRank R s i ψ) : HasBoundedRank R s i (φ ⊓ ψ) :=
  .imp (.imp (by simpa only [Bool.not_not] using hφ)
    (.imp (by simpa only [Bool.not_not] using hψ) .falsum)) .falsum
/-- Closure under disjunction. -/
theorem sup {φ ψ : (ls2RelLang R).BoundedFormula α n} (hφ : HasBoundedRank R s i φ)
    (hψ : HasBoundedRank R s i ψ) : HasBoundedRank R s i (φ ⊔ ψ) :=
  .imp (.imp (by simpa only [Bool.not_not] using hφ) .falsum) hψ
/-- Monotonicity of `HasBoundedRank` in the alternation rank `i`. -/
theorem mono (hij : i ≤ j) {φ : (ls2RelLang R).BoundedFormula α n} (h : HasBoundedRank R s i φ) :
    HasBoundedRank R s j φ := by
  induction hij with | refl => exact h | step _ ih => exact ih.of_succ
/-- Every quantifier-free formula has every bounded rank `(s, i)`. -/
theorem of_isQF {φ : (ls2RelLang R).BoundedFormula α n} (h : φ.IsQF) : HasBoundedRank R s i φ := by
  induction h generalizing s with
  | falsum => exact .falsum
  | of_isAtomic ha => cases ha with | equal _ _ => exact .equal _ _ | rel _ _ => exact .rel _ _
  | imp _ _ ih1 ih2 => exact .imp (ih1 (s := !s)) (ih2 (s := s))
/-- At rank `0`, polarity is irrelevant: `Σ^b_0 = Π^b_0`. -/
theorem flip_zero {φ : (ls2RelLang R).BoundedFormula α n} (h : HasBoundedRank R s 0 φ) :
    HasBoundedRank R (!s) 0 φ := by
  generalize hi : (0 : ℕ) = k at h
  induction h with
  | falsum => exact .falsum | equal _ _ => exact .equal _ _ | rel _ _ => exact .rel _ _
  | imp _ _ ih1 ih2 => exact .imp (by simpa only [Bool.not_not] using ih1 hi) (ih2 hi)
  | sbAll t _ ih => exact .sbAll t (ih hi)
  | bAll _ _ _ | of_flip _ _ | of_succ _ _ => exact absurd hi.symm (Nat.succ_ne_zero _)
private lemma subst_leBD_bound (tf : α → (ls2RelLang R).Term β)
    (t : (ls2RelLang R).Term (α ⊕ Fin n)) :
    (ls2LeBD (Term.var (Sum.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc))).subst tf =
      ls2LeBD (Term.var (Sum.inr (Fin.last n)))
        ((t.subst (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr))).relabel
          (Sum.map id Fin.castSucc)) := by
  simp only [ls2LeBD, BoundedFormula.subst, BoundedFormula.mapTermRel]
  refine congrArg (BoundedFormula.rel _) (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => ?_)
  induction t with
  | var x =>
    rcases x with a | _
    · simp only [Term.relabel, Term.subst, Sum.map_inl, id_eq, Sum.elim_inl, Function.comp_apply]
      rw [Term.relabel_relabel]
      rfl
    · rfl
  | func f _ ih => exact congrArg (Term.func f) (funext ih)
/-- Term substitution into free variables preserves `HasBoundedRank`. -/
theorem subst {φ : (ls2RelLang R).BoundedFormula α n} (h : HasBoundedRank R s i φ)
    (tf : α → (ls2RelLang R).Term β) : HasBoundedRank R s i (φ.subst tf) := by
  induction h with
  | falsum => exact .falsum | equal _ _ => exact .equal _ _ | rel _ _ => exact .rel _ _
  | imp _ _ ih1 ih2 => exact .imp (ih1 tf) (ih2 tf)
  | sbAll t _ ih =>
    change HasBoundedRank R _ _ (∀' ((ls2LeBD _ _).subst tf ⟹ _))
    have hlen : (ls2Len t).subst (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr)) =
        ls2Len (t.subst (Sum.elim (Term.relabel Sum.inl ∘ tf) (Term.var ∘ Sum.inr))) := by
      simp only [ls2Len, Term.subst]
      exact congrArg _ (funext fun | ⟨0, _⟩ => rfl)
    rw [subst_leBD_bound, hlen]
    exact .sbAll _ (ih tf)
  | bAll _ _ ih =>
    change HasBoundedRank R _ _ (∀' ((ls2LeBD _ _).subst tf ⟹ _))
    rw [subst_leBD_bound]
    exact .bAll _ (ih tf)
  | of_flip _ ih => exact (ih tf).of_flip | of_succ _ ih => exact (ih tf).of_succ
private lemma relabel_leBD_bound (g : α → β ⊕ Fin m) (t : (ls2RelLang R).Term (α ⊕ Fin n)) :
    (ls2LeBD (Term.var (Sum.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc))).relabel g =
      ls2LeBD (Term.var (Sum.inr (Fin.last (m + n))))
        ((t.relabel (BoundedFormula.relabelAux g n)).relabel (Sum.map id Fin.castSucc)) := by
  simp only [ls2LeBD, BoundedFormula.relabel, BoundedFormula.mapTermRel]
  refine congrArg (BoundedFormula.rel _) (funext fun
    | ⟨0, _⟩ => congrArg (Term.var ∘ Sum.inr) (Fin.ext rfl)
    | ⟨1, _⟩ => (Term.relabel_relabel _ _ _).trans ((congrArg t.relabel (funext fun
      | .inl a => by
        cases hga : g a with
        | inl _ => simp [BoundedFormula.relabelAux, hga]
        | inr _ =>
          simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl, id_eq, hga,
            Equiv.sumAssoc_apply_inl_inr, Sum.map_inr, finSumFinEquiv_apply_left]
          exact congrArg Sum.inr (Fin.ext rfl)
      | .inr _ => by simp [BoundedFormula.relabelAux, Fin.natAdd, Fin.castSucc])).trans
      (Term.relabel_relabel _ _ _).symm))
/-- Variable relabeling into `β ⊕ Fin m` preserves `HasBoundedRank`. -/
theorem relabel {φ : (ls2RelLang R).BoundedFormula α n} (h : HasBoundedRank R s i φ)
    (g : α → β ⊕ Fin m) : HasBoundedRank R s i (φ.relabel g) := by
  induction h with
  | falsum => exact .falsum | equal _ _ => exact .equal _ _ | rel _ _ => exact .rel _ _
  | imp _ _ ih1 ih2 => exact BoundedFormula.relabel_imp g _ _ ▸ .imp (ih1 g) (ih2 g)
  | sbAll t _ ih =>
    rw [ls2SBAll, ls2BAll, BoundedFormula.relabel_all, BoundedFormula.relabel_imp,
      relabel_leBD_bound,
      show (ls2Len t).relabel _ = ls2Len (t.relabel _) from congrArg _ (funext fun | ⟨0, _⟩ => rfl)]
    exact .sbAll _ (ih g)
  | bAll _ _ ih =>
    rw [ls2BAll, BoundedFormula.relabel_all, BoundedFormula.relabel_imp, relabel_leBD_bound]
    exact .bAll _ (ih g)
  | of_flip _ ih => exact (ih g).of_flip | of_succ _ ih => exact (ih g).of_succ
end HasBoundedRank

/-! ### 3. Buss's 32 `BASIC` Axioms and Theories `S^i_2`, `T^i_2`, `LIND`, `LMAX` -/

section BasicAxioms
local notation:max "zₜ" => ls2Zero
local notation:max "Sₜ" => ls2Succ
local notation:max "oₜ" => ls2Succ ls2Zero
local notation:max "tₜ" => ls2Succ (ls2Succ ls2Zero)
local notation:max "Hₜ" => ls2Half
local notation:max "Lₜ" => ls2Len
local infixl:78 " +ₜ " => ls2Add
local infixl:82 " *ₜ " => ls2Mul
local infixl:86 " #ₜ " => ls2Smash
local infix:72 " ≤ₜ " => ls2Le
local infix:72 " =ₜ " => Term.equal
local notation:max "v₀" => Term.var 0
local notation:max "v₁" => Term.var 1
local notation:max "v₂" => Term.var 2
local notation:max "v₃" => Term.var 3
/-- The 32 open axioms of Buss's `BASIC` indexed by `Fin 32` (Buss 1986, §2.2). -/
@[expose] noncomputable def basicAxiom (R : ℕ → Type) : Fin 32 → (ls2RelLang R).Sentence
  | ⟨0, _⟩ => closeAll (Fin 2) (v₁ ≤ₜ v₀ ⟹ v₁ ≤ₜ Sₜ v₀)
  | ⟨1, _⟩ => closeAll (Fin 1) (∼(v₀ =ₜ Sₜ v₀))
  | ⟨2, _⟩ => closeAll (Fin 1) (zₜ ≤ₜ v₀)
  | ⟨3, _⟩ => closeAll (Fin 2) ((v₀ ≤ₜ v₁ ⊓ ∼(v₀ =ₜ v₁)).iff (Sₜ v₀ ≤ₜ v₁))
  | ⟨4, _⟩ => closeAll (Fin 1) (∼(v₀ =ₜ zₜ) ⟹ ∼(tₜ *ₜ v₀ =ₜ zₜ))
  | ⟨5, _⟩ => closeAll (Fin 2) (v₁ ≤ₜ v₀ ⊔ v₀ ≤ₜ v₁)
  | ⟨6, _⟩ => closeAll (Fin 2) ((v₀ ≤ₜ v₁ ⊓ v₁ ≤ₜ v₀) ⟹ v₀ =ₜ v₁)
  | ⟨7, _⟩ => closeAll (Fin 3) ((v₀ ≤ₜ v₁ ⊓ v₁ ≤ₜ v₂) ⟹ v₀ ≤ₜ v₂)
  | ⟨8, _⟩ => closeAll Empty (Lₜ zₜ =ₜ zₜ)
  | ⟨9, _⟩ => closeAll (Fin 1)
      (∼(v₀ =ₜ zₜ) ⟹ (Lₜ (tₜ *ₜ v₀) =ₜ Sₜ (Lₜ v₀) ⊓ Lₜ (Sₜ (tₜ *ₜ v₀)) =ₜ Sₜ (Lₜ v₀)))
  | ⟨10, _⟩ => closeAll Empty (Lₜ oₜ =ₜ oₜ)
  | ⟨11, _⟩ => closeAll (Fin 2) (v₀ ≤ₜ v₁ ⟹ Lₜ v₀ ≤ₜ Lₜ v₁)
  | ⟨12, _⟩ => closeAll (Fin 2) (Lₜ (v₀ #ₜ v₁) =ₜ Sₜ (Lₜ v₀ *ₜ Lₜ v₁))
  | ⟨13, _⟩ => closeAll (Fin 1) (zₜ #ₜ v₀ =ₜ oₜ)
  | ⟨14, _⟩ => closeAll (Fin 1) (∼(v₀ =ₜ zₜ) ⟹
      (oₜ #ₜ (tₜ *ₜ v₀) =ₜ tₜ *ₜ (oₜ #ₜ v₀) ⊓ oₜ #ₜ Sₜ (tₜ *ₜ v₀) =ₜ tₜ *ₜ (oₜ #ₜ v₀)))
  | ⟨15, _⟩ => closeAll (Fin 3) (Lₜ v₀ =ₜ Lₜ v₁ ⟹ v₀ #ₜ v₂ =ₜ v₁ #ₜ v₂)
  | ⟨16, _⟩ => closeAll (Fin 4) (Lₜ v₀ =ₜ Lₜ v₁ +ₜ Lₜ v₂ ⟹ v₀ #ₜ v₃ =ₜ (v₁ #ₜ v₃) *ₜ (v₂ #ₜ v₃))
  | ⟨17, _⟩ => closeAll (Fin 2) (v₀ #ₜ v₁ =ₜ v₁ #ₜ v₀)
  | ⟨18, _⟩ => closeAll Empty (Hₜ zₜ =ₜ zₜ)
  | ⟨19, _⟩ => closeAll (Fin 2) ((Hₜ v₀ =ₜ v₁).iff (tₜ *ₜ v₁ =ₜ v₀ ⊔ Sₜ (tₜ *ₜ v₁) =ₜ v₀))
  | ⟨20, _⟩ => closeAll (Fin 2) (v₀ ≤ₜ v₁ ⟹ Hₜ v₀ ≤ₜ Hₜ v₁)
  | ⟨21, _⟩ => closeAll (Fin 1) (v₀ +ₜ zₜ =ₜ v₀)
  | ⟨22, _⟩ => closeAll (Fin 2) (v₀ +ₜ Sₜ v₁ =ₜ Sₜ (v₀ +ₜ v₁))
  | ⟨23, _⟩ => closeAll (Fin 2) (v₀ +ₜ v₁ =ₜ v₁ +ₜ v₀)
  | ⟨24, _⟩ => closeAll (Fin 3) (v₀ +ₜ (v₁ +ₜ v₂) =ₜ (v₀ +ₜ v₁) +ₜ v₂)
  | ⟨25, _⟩ => closeAll (Fin 3) ((v₀ ≤ₜ v₁).iff (v₀ +ₜ v₂ ≤ₜ v₁ +ₜ v₂))
  | ⟨26, _⟩ => closeAll (Fin 1) (v₀ *ₜ zₜ =ₜ zₜ)
  | ⟨27, _⟩ => closeAll (Fin 2) (v₀ *ₜ Sₜ v₁ =ₜ v₀ *ₜ v₁ +ₜ v₀)
  | ⟨28, _⟩ => closeAll (Fin 2) (v₀ *ₜ v₁ =ₜ v₁ *ₜ v₀)
  | ⟨29, _⟩ => closeAll (Fin 3) (v₀ *ₜ (v₁ +ₜ v₂) =ₜ v₀ *ₜ v₁ +ₜ v₀ *ₜ v₂)
  | ⟨30, _⟩ => closeAll (Fin 3) (oₜ ≤ₜ v₀ ⟹ (v₀ *ₜ v₁ ≤ₜ v₀ *ₜ v₂).iff (v₁ ≤ₜ v₂))
  | ⟨31, _⟩ => closeAll (Fin 3) (v₀ *ₜ (v₁ *ₜ v₂) =ₜ (v₀ *ₜ v₁) *ₜ v₂)
  | ⟨n + 32, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 32 n))
end BasicAxioms

/-- Buss's finite 32-axiom open theory `BASIC` in `L_{S_2}(R)` (Buss 1986, §2.2). -/
@[expose] noncomputable def basicRelTheory (R : ℕ → Type) : (ls2RelLang R).Theory :=
  Set.range (basicAxiom R)
/-- Unrelativized `BASIC` theory in `L_{S_2}` (Buss 1986, §2.2). -/
noncomputable abbrev basicTheory : ls2Lang.Theory := basicRelTheory (fun _ => PEmpty)

/-- `BASIC` is a universal first-order theory. -/
theorem isUniversal_basicRelTheory (R : ℕ → Type) : (basicRelTheory R).IsUniversal := by
  refine ⟨fun _ ⟨k, hk⟩ => ?_⟩
  subst hk
  have hE {α} (a b : (ls2RelLang R).Term α) : (a.equal b).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have hL {α} (a b : (ls2RelLang R).Term α) : (ls2Le a b).IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF
  have hI {α} {a b : (ls2RelLang R).Formula α} (ha : a.IsQF) (hb : b.IsQF) :
      (a.iff b).IsQF := (ha.imp hb).inf (hb.imp ha)
  fin_cases k <;> exact isUniversal_closeAll _ (by
    first
      | exact hE _ _ | exact hL _ _ | exact (hE _ _).not | exact (hL _ _).imp (hL _ _)
      | exact (hE _ _).imp (hE _ _) | exact (hL _ _).sup (hL _ _)
      | exact ((hL _ _).inf (hL _ _)).imp (hE _ _) | exact ((hL _ _).inf (hL _ _)).imp (hL _ _)
      | exact (hE _ _).not.imp (hE _ _).not | exact (hE _ _).not.imp ((hE _ _).inf (hE _ _))
      | exact hI ((hL _ _).inf (hE _ _).not) (hL _ _)
      | exact hI (hE _ _) ((hE _ _).sup (hE _ _)) | exact hI (hL _ _) (hL _ _)
      | exact (hL _ _).imp (hI (hL _ _) (hL _ _)))

section Schemes
variable {R : ℕ → Type}
/-- Substitute term `t` for the induction variable `Sum.inl ()` in `φ : Formula (Unit ⊕ Fin k)`. -/
@[expose] def substIndVar {k : ℕ} {α : Type} (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k))
    (t : (ls2RelLang R).Term α) (p : Fin k → (ls2RelLang R).Term α) : (ls2RelLang R).Formula α :=
  φ.subst (Sum.elim (fun _ => t) p)
/-- Realization of `substIndVar`. -/
@[simp, fo_realize] theorem realize_substIndVar {k α} {M : Type*} [(ls2RelLang R).Structure M]
    (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) (t : (ls2RelLang R).Term α)
    (p : Fin k → (ls2RelLang R).Term α) (v : α → M) :
    (substIndVar φ t p).Realize v ↔
      φ.Realize (Sum.elim (fun _ => t.realize v) (fun i => (p i).realize v)) := by
  fo_simp [substIndVar]
  exact iff_of_eq (congrArg φ.Realize (funext fun | .inl () => rfl | .inr _ => rfl))
private noncomputable def indSchemeAxiom {k : ℕ}
    (sL sR sC : (ls2RelLang R).Term (Fin k ⊕ Unit) → (ls2RelLang R).Term (Fin k ⊕ Unit))
    (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) : (ls2RelLang R).Sentence :=
  let v : (ls2RelLang R).Term (Fin k ⊕ Unit) := Term.var (Sum.inr ())
  closeAll (Fin k) ((substIndVar φ ls2Zero Term.var ⊓
    Formula.iAlls Unit (substIndVar φ (sL v) (Term.var ∘ Sum.inl) ⟹
      substIndVar φ (sR v) (Term.var ∘ Sum.inl))) ⟹
    Formula.iAlls Unit (substIndVar φ (sC v) (Term.var ∘ Sum.inl)))
/-- Polynomial induction (`PIND`) sentence for `φ(x, p⃗)` (Buss 1986, §2.2). -/
noncomputable def pindAxiom {k : ℕ} (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :=
  indSchemeAxiom ls2Half id id φ
/-- Ordinary induction (`IND`) sentence for `φ(x, p⃗)` (Buss 1986, §2.2). -/
noncomputable def indAxiom {k : ℕ} (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :=
  indSchemeAxiom id ls2Succ id φ
/-- Length induction (`LIND`) sentence for `φ(x, p⃗)` (Buss 1986, §2.2). -/
noncomputable def lindAxiom {k : ℕ} (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :=
  indSchemeAxiom id ls2Succ ls2Len φ
/-- Length maximization (`LMAX`) sentence for `φ(x, p⃗)`. -/
noncomputable def lmaxAxiom {k : ℕ} (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    (ls2RelLang R).Sentence :=
  let aT {n} : (ls2RelLang R).Term ((Unit ⊕ Fin k) ⊕ Fin n) := Term.var (Sum.inl (Sum.inl ()))
  let φAt {n} (j : Fin n) := BoundedFormula.relabel
    (Sum.elim (fun _ => Sum.inr j) (fun i => Sum.inl (Sum.inr i))) φ
  let x : (ls2RelLang R).Term ((Unit ⊕ Fin k) ⊕ Fin 2) := Term.var (Sum.inr 0)
  let y : (ls2RelLang R).Term ((Unit ⊕ Fin k) ⊕ Fin 2) := Term.var (Sum.inr 1)
  closeAll (Unit ⊕ Fin k) (ls2SBEx aT (φAt (0 : Fin 1)) ⟹ ls2SBEx aT (φAt (0 : Fin 1) ⊓
    ls2SBAll aT ((ls2LeBD x y ⊓ ∼(x.bdEqual y)) ⟹ ∼(φAt (1 : Fin 2)))))
/-- Helper building `BASIC + Σ^b_i(R)`-scheme theories. -/
@[expose] noncomputable def sigmaBSchemeTheory (R : ℕ → Type) (i : ℕ)
    (ax : ∀ {k : ℕ}, (ls2RelLang R).Formula (Unit ⊕ Fin k) → (ls2RelLang R).Sentence) :
    (ls2RelLang R).Theory :=
  basicRelTheory R ∪
    { ψ | ∃ (k : ℕ) (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)), IsSigmaB i φ ∧ ψ = ax φ }
/-- Relativized `S^i_2(R) = BASIC + Σ^b_i(R)-PIND` (Buss 1986, §2.2). -/
@[expose] noncomputable def s2RelTheory (R : ℕ → Type) (i : ℕ) := sigmaBSchemeTheory R i pindAxiom
/-- Unrelativized `S^i_2 = BASIC + Σ^b_i-PIND` (Buss 1986, §2.2). -/
noncomputable abbrev s2Theory (i : ℕ) : ls2Lang.Theory := s2RelTheory (fun _ => PEmpty) i
/-- Relativized `T^i_2(R) = BASIC + Σ^b_i(R)-IND` (Buss 1986, §2.2). -/
@[expose] noncomputable def t2RelTheory (R : ℕ → Type) (i : ℕ) := sigmaBSchemeTheory R i indAxiom
/-- Unrelativized `T^i_2 = BASIC + Σ^b_i-IND` (Buss 1986, §2.2). -/
noncomputable abbrev t2Theory (i : ℕ) : ls2Lang.Theory := t2RelTheory (fun _ => PEmpty) i
/-- Relativized `BASIC + Σ^b_i(R)-LIND` (Buss 1986, §2.2). -/
@[expose] noncomputable def lindRelTheory (R : ℕ → Type) (i : ℕ) := sigmaBSchemeTheory R i lindAxiom
/-- Relativized `BASIC + Σ^b_i(R)-LMAX`. -/
@[expose] noncomputable def lmaxRelTheory (R : ℕ → Type) (i : ℕ) := sigmaBSchemeTheory R i lmaxAxiom
variable {k : ℕ} {M : Type*} [(ls2RelLang R).Structure M]
private lemma realize_indSchemeAxiom
    (sL sR sC : (ls2RelLang R).Term (Fin k ⊕ Unit) → (ls2RelLang R).Term (Fin k ⊕ Unit))
    (fL fR fC : M → M)
    (hL : ∀ p u, (sL (Term.var (Sum.inr ()))).realize (Sum.elim p u) = fL (u ()))
    (hR : ∀ p u, (sR (Term.var (Sum.inr ()))).realize (Sum.elim p u) = fR (u ()))
    (hC : ∀ p u, (sC (Term.var (Sum.inr ()))).realize (Sum.elim p u) = fC (u ()))
    (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) : M ⊨ indSchemeAxiom sL sR sC φ ↔
      ∀ p : Fin k → M, φ.Realize (Sum.elim (fun _ => zVal (R := R)) p) →
        (∀ x : M, φ.Realize (Sum.elim (fun _ => fL x) p) → φ.Realize (Sum.elim (fun _ => fR x) p)) →
        ∀ y : M, φ.Realize (Sum.elim (fun _ => fC y) p) := by
  fo_simp [indSchemeAxiom, hL, hR, hC]
  exact forall_congr' fun _ => ⟨fun h h0 hs y => h ⟨h0, fun u => hs (u ())⟩ (fun _ => y),
    fun h ⟨h0, hs⟩ u => h h0 (fun x => hs (fun _ => x)) (u ())⟩
/-- Realization characterization of `pindAxiom`. -/
@[simp, fo_realize] theorem realize_pindAxiom (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    M ⊨ pindAxiom φ ↔ ∀ p : Fin k → M, φ.Realize (Sum.elim (fun _ => zVal (R := R)) p) →
      (∀ x : M, φ.Realize (Sum.elim (fun _ => halfVal (R := R) x) p) →
        φ.Realize (Sum.elim (fun _ => x) p)) → ∀ y : M, φ.Realize (Sum.elim (fun _ => y) p) :=
  realize_indSchemeAxiom ls2Half id id (halfVal (R := R)) id id
    (fun _ _ => by fo_simp) (fun _ _ => rfl) (fun _ _ => rfl) φ
/-- Realization characterization of `indAxiom`. -/
@[simp, fo_realize] theorem realize_indAxiom (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    M ⊨ indAxiom φ ↔ ∀ p : Fin k → M, φ.Realize (Sum.elim (fun _ => zVal (R := R)) p) →
      (∀ x : M, φ.Realize (Sum.elim (fun _ => x) p) →
        φ.Realize (Sum.elim (fun _ => sVal (R := R) x) p)) →
      ∀ y : M, φ.Realize (Sum.elim (fun _ => y) p) :=
  realize_indSchemeAxiom id ls2Succ id id (sVal (R := R)) id
    (fun _ _ => rfl) (fun _ _ => by fo_simp) (fun _ _ => rfl) φ
/-- Realization characterization of `lindAxiom`. -/
@[simp, fo_realize] theorem realize_lindAxiom (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    M ⊨ lindAxiom φ ↔ ∀ p : Fin k → M, φ.Realize (Sum.elim (fun _ => zVal (R := R)) p) →
      (∀ x : M, φ.Realize (Sum.elim (fun _ => x) p) →
        φ.Realize (Sum.elim (fun _ => sVal (R := R) x) p)) →
      ∀ a : M, φ.Realize (Sum.elim (fun _ => lenVal (R := R) a) p) :=
  realize_indSchemeAxiom id ls2Succ ls2Len id (sVal (R := R)) (lenVal (R := R))
    (fun _ _ => rfl) (fun _ _ => by fo_simp) (fun _ _ => by fo_simp) φ
/-- Realization characterization of `lmaxAxiom`. -/
@[simp, fo_realize] theorem realize_lmaxAxiom (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    M ⊨ lmaxAxiom φ ↔ ∀ (a : M) (p : Fin k → M),
      (∃ x : M, leRel (R := R) x (lenVal (R := R) a) ∧ φ.Realize (Sum.elim (fun _ => x) p)) →
      ∃ x : M, leRel (R := R) x (lenVal (R := R) a) ∧ φ.Realize (Sum.elim (fun _ => x) p) ∧
        ∀ y : M, leRel (R := R) y (lenVal (R := R) a) → ltRel (R := R) x y →
          ¬ φ.Realize (Sum.elim (fun _ => y) p) := by
  have hrel {n} (j : Fin n) (v : Unit ⊕ Fin k → M) (xs : Fin n → M) :
      (BoundedFormula.relabel (Sum.elim (fun _ => Sum.inr j) (fun i => Sum.inl (Sum.inr i)))
        φ).Realize v xs ↔ φ.Realize (Sum.elim (fun _ => xs j) (fun i => v (Sum.inr i))) := by
    rw [BoundedFormula.realize_relabel, Formula.Realize]
    exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
      (funext fun | .inl () => rfl | .inr _ => rfl) (Subsingleton.elim _ _))
  fo_simp [lmaxAxiom, Formula.Realize, ls2SBEx, ls2SBAll, ltRel, hrel, snoc_zero, Fin.snoc_last]
  exact ⟨fun h a p => by simpa [and_assoc] using h (Sum.elim (fun _ => a) p),
    fun h v => by simpa [and_assoc] using h (v (Sum.inl ())) (fun i => v (Sum.inr i))⟩
end Schemes

/-! ### 4. Standard `ℕ` Models of `BASIC`, `S^i_2`, and `T^i_2` -/

private lemma nat_size_two_mul_add {x b : ℕ} (hb : b ≤ 1) (hx : b = 0 → x ≠ 0) :
    (2 * x + b).size = x.size + 1 := by
  by_cases h0 : x = 0
  · obtain rfl : b = 1 := by omega
    simp [h0]
  · refine le_antisymm (Nat.size_le.mpr ?_) (Nat.succ_le_of_lt (Nat.lt_size.mpr ?_))
    · have := Nat.lt_size_self x
      rw [Nat.pow_succ]
      omega
    · have hpos := Nat.size_pos.mpr (Nat.pos_of_ne_zero h0)
      have hge := Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
      rw [show x.size = x.size - 1 + 1 by omega, Nat.pow_succ]
      omega

section NatModels
variable {R : ℕ → Type} (oracleInterp : ∀ {n : ℕ}, R n → (Fin n → ℕ) → Prop)
/-- Standard `ℕ` models `basicRelTheory R` for any oracle interpretation. -/
theorem nat_models_basicRelTheory :
    @Theory.Model (ls2RelLang R) ℕ (natLS2RelStructure oracleInterp) (basicRelTheory R) := by
  let _ : (ls2RelLang R).Structure ℕ := natLS2RelStructure oracleInterp
  rw [Theory.model_iff]
  rintro _ ⟨k, rfl⟩
  fin_cases k <;>
    fo_simp [basicAxiom, zVal, sVal, addVal, mulVal, halfVal, lenVal, smashVal,
      leRel, Structure.funMap, Structure.RelMap, natLS2RelStructure]
  all_goals
    try decide
    try exact fun v => by omega
    try exact fun v h => Nat.size_le_size h
    try exact fun v => Nat.size_pow
    try exact fun v => Nat.mul_succ _ _
    try exact fun v => Nat.mul_comm _ _
    try exact fun v => Nat.mul_add _ _ _
    try exact fun v h => Nat.mul_le_mul_left_iff (by omega)
    try exact fun v => (Nat.mul_assoc _ _ _).symm
  · exact fun v hx => ⟨nat_size_two_mul_add (b := 0) (by omega) (fun _ => hx),
      nat_size_two_mul_add (b := 1) (by omega) (fun _ => by omega)⟩
  · exact fun v => by simp only [Nat.size_zero, Nat.zero_mul, Nat.pow_zero]
  · intro v ha
    have hm0 : (2 * v 0).size = (v 0).size + 1 :=
      nat_size_two_mul_add (x := v 0) (b := 0) (by omega) (fun _ => ha)
    have hm1 := nat_size_two_mul_add (x := v 0) (b := 1) (by omega) (fun _ => by omega)
    have h1 : (0 + 1 : ℕ).size = 1 := rfl
    simp only [h1, one_mul, hm0, hm1, Nat.pow_succ]
    exact ⟨by omega, by omega⟩
  · exact fun v h => by rw [h]
  · exact fun v h => by rw [h, Nat.add_mul, Nat.pow_add]
  · exact fun v => by rw [Nat.mul_comm (v 0).size]
/-- Standard `ℕ` models `s2RelTheory R i` for every `i : ℕ`. -/
theorem nat_models_s2RelTheory (i : ℕ) :
    @Theory.Model (ls2RelLang R) ℕ (natLS2RelStructure oracleInterp) (s2RelTheory R i) := by
  let _ : (ls2RelLang R).Structure ℕ := natLS2RelStructure oracleInterp
  refine Theory.Model.union (nat_models_basicRelTheory oracleInterp) ⟨fun _ ⟨_, _, _, h⟩ => ?_⟩
  rw [h, realize_pindAxiom]
  refine fun p h0 hstep y => Nat.strongRecOn y fun n ih => ?_
  by_cases hn : n = 0
  · exact hn ▸ h0
  · exact hstep n (ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)))
/-- Standard `ℕ` models `t2RelTheory R i` for every `i : ℕ`. -/
theorem nat_models_t2RelTheory (i : ℕ) :
    @Theory.Model (ls2RelLang R) ℕ (natLS2RelStructure oracleInterp) (t2RelTheory R i) := by
  let _ : (ls2RelLang R).Structure ℕ := natLS2RelStructure oracleInterp
  refine Theory.Model.union (nat_models_basicRelTheory oracleInterp) ⟨fun _ ⟨_, _, _, h⟩ => ?_⟩
  rw [h, realize_indAxiom]
  intro p h0 hstep y
  induction y with | zero => exact h0 | succ n ih => exact hstep n ih
end NatModels
/-- Standard `ℕ` models `basicTheory`. -/
theorem nat_models_basicTheory : @Theory.Model ls2Lang ℕ natLS2Structure basicTheory :=
  nat_models_basicRelTheory _
/-- Standard `ℕ` models `s2Theory i`. -/
theorem nat_models_s2Theory (i : ℕ) : @Theory.Model ls2Lang ℕ natLS2Structure (s2Theory i) :=
  nat_models_s2RelTheory _ i
/-- Standard `ℕ` models `t2Theory i`. -/
theorem nat_models_t2Theory (i : ℕ) : @Theory.Model ls2Lang ℕ natLS2Structure (t2Theory i) :=
  nat_models_t2RelTheory _ i

/-! ### 5. `BASIC` Algebra and Model-Theoretic Bootstrapping (`S^i_2`, `T^i_2`, `LIND`, `LMAX`) -/

section ModelBootstrapping
variable {R : ℕ → Type}
local notation:max "z₀" => zVal (R := R)
local notation:max "Sₘ" => sVal (R := R)
local notation:max "o₀" => sVal (R := R) (zVal (R := R))
local notation:max "t₀" => sVal (R := R) (sVal (R := R) (zVal (R := R)))
local infixl:65 " +ₘ " => addVal (R := R)
local infixl:70 " *ₘ " => mulVal (R := R)
local notation:max "halfₘ" => halfVal (R := R)
local notation:max "lenₘ" => lenVal (R := R)
local infixl:75 " #ₘ " => smashVal (R := R)
local infix:50 " ≤ₘ " => leRel (R := R)
local infix:50 " <ₘ " => ltRel (R := R)

section BasicModelProps
variable {M : Type*} [(ls2RelLang R).Structure M] [hM : M ⊨ basicRelTheory R]
/-- Every model of `basicRelTheory R` satisfies each indexed axiom `basicAxiom R k`. -/
theorem models_basicAxiom (k : Fin 32) : M ⊨ basicAxiom R k :=
  (Theory.model_iff (basicRelTheory R)).mp hM _ ⟨k, rfl⟩
private lemma bx {V : Type} [Finite V] {φ : (ls2RelLang R).Formula V}
    (k : Fin 32) (hk : basicAxiom R k = closeAll V φ) (v : V → M) : φ.Realize v :=
  (realize_closeAll V φ).mp (hk ▸ models_basicAxiom k) v
/-- `y ≤ x → y ≤ S(x)` in every model of `BASIC`. -/
theorem basic_le_succ_of_le {x y : M} (h : y ≤ₘ x) : y ≤ₘ Sₘ x := by
  simpa [h] using bx (R := R) 0 rfl ![x, y]
/-- `0 ≤ x` in every model of `BASIC`. -/
@[simp] theorem basic_zero_le (x : M) : z₀ ≤ₘ x := by simpa using bx (R := R) 2 rfl ![x]
/-- `x < y ↔ S(x) ≤ y` in every model of `BASIC`. -/
theorem basic_lt_iff_succ_le (x y : M) : x <ₘ y ↔ Sₘ x ≤ₘ y := by
  simpa [ltRel] using bx (R := R) 3 rfl ![x, y]
/-- Totality of `≤` in every model of `BASIC`. -/
theorem basic_le_total (x y : M) : y ≤ₘ x ∨ x ≤ₘ y := by simpa using bx (R := R) 5 rfl ![x, y]
/-- Reflexivity of `≤` in every model of `BASIC`. -/
@[simp] theorem basic_le_refl (x : M) : x ≤ₘ x := (basic_le_total (R := R) x x).elim id id
/-- Antisymmetry of `≤` in every model of `BASIC`. -/
theorem basic_le_antisymm {x y : M} (h1 : x ≤ₘ y) (h2 : y ≤ₘ x) : x = y := by
  simpa [h1, h2] using bx (R := R) 6 rfl ![x, y]
/-- Transitivity of `≤` in every model of `BASIC`. -/
theorem basic_le_trans {x y z : M} (h1 : x ≤ₘ y) (h2 : y ≤ₘ z) : x ≤ₘ z := by
  simpa [h1, h2, Matrix.cons_val_two] using bx (R := R) 7 rfl ![x, y, z]
/-- `|0| = 0` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_len_zero : lenₘ (z₀ : M) = z₀ := by
  simpa using bx (R := R) 8 rfl Empty.elim
/-- `|1| = 1` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_len_one : lenₘ (o₀ : M) = o₀ := by
  simpa using bx (R := R) 10 rfl Empty.elim
/-- Monotonicity of binary length `|·|` in every model of `BASIC`. -/
theorem basic_len_mono {x y : M} (h : x ≤ₘ y) : lenₘ x ≤ₘ lenₘ y := by
  simpa [h] using bx (R := R) 11 rfl ![x, y]
/-- `|x # y| = S(|x| · |y|)` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_len_smash (x y : M) :
    lenₘ (x #ₘ y) = Sₘ (lenₘ x *ₘ lenₘ y) := by simpa using bx (R := R) 12 rfl ![x, y]
/-- `0 # a = 1` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_zero_smash (a : M) : z₀ #ₘ a = o₀ := by
  simpa using bx (R := R) 13 rfl ![a]
/-- Commutativity of smash `#` in every model of `BASIC`. -/
theorem basic_smash_comm (a b : M) : a #ₘ b = b #ₘ a := by simpa using bx (R := R) 17 rfl ![a, b]
/-- Characterization of halving `⌊a / 2⌋ = b ↔ 2b = a ∨ S(2b) = a` in `BASIC`. -/
theorem basic_half_eq_iff (a b : M) : halfₘ a = b ↔ t₀ *ₘ b = a ∨ Sₘ (t₀ *ₘ b) = a := by
  simpa using bx (R := R) 19 rfl ![a, b]
/-- Monotonicity of halving `⌊· / 2⌋` in every model of `BASIC`. -/
theorem basic_half_mono {a b : M} (h : a ≤ₘ b) : halfₘ a ≤ₘ halfₘ b := by
  simpa [h] using bx (R := R) 20 rfl ![a, b]
/-- `a + 0 = a` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_add_zero (a : M) : a +ₘ z₀ = a := by
  simpa using bx (R := R) 21 rfl ![a]
/-- `a + S(b) = S(a + b)` in every model of `BASIC`. -/
theorem basic_add_succ (a b : M) : a +ₘ Sₘ b = Sₘ (a +ₘ b) := by
  simpa using bx (R := R) 22 rfl ![a, b]
/-- Commutativity of `+` in every model of `BASIC`. -/
theorem basic_add_comm (a b : M) : a +ₘ b = b +ₘ a := by simpa using bx (R := R) 23 rfl ![a, b]
/-- Associativity of `+` in every model of `BASIC`. -/
theorem basic_add_assoc (a b c : M) : a +ₘ (b +ₘ c) = (a +ₘ b) +ₘ c := by
  simpa [Matrix.cons_val_two] using bx (R := R) 24 rfl ![a, b, c]
/-- `a · 0 = 0` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_mul_zero (a : M) : a *ₘ z₀ = z₀ := by
  simpa using bx (R := R) 26 rfl ![a]
/-- `a · S(b) = a · b + a` in every model of `BASIC`. -/
theorem basic_mul_succ (a b : M) : a *ₘ Sₘ b = a *ₘ b +ₘ a := by
  simpa using bx (R := R) 27 rfl ![a, b]
/-- Commutativity of `·` in every model of `BASIC`. -/
theorem basic_mul_comm (a b : M) : a *ₘ b = b *ₘ a := by simpa using bx (R := R) 28 rfl ![a, b]
/-- Associativity of `·` in every model of `BASIC`. -/
theorem basic_mul_assoc (a b c : M) : a *ₘ (b *ₘ c) = (a *ₘ b) *ₘ c := by
  simpa [Matrix.cons_val_two] using bx (R := R) 31 rfl ![a, b, c]
/-- `0 + a = a` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_zero_add (a : M) : z₀ +ₘ a = a :=
  (basic_add_comm _ _).trans (basic_add_zero a)
/-- `0 · a = 0` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_zero_mul (a : M) : z₀ *ₘ a = z₀ :=
  (basic_mul_comm _ _).trans (basic_mul_zero a)
/-- `a + 1 = S(a)` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_add_one (a : M) : a +ₘ o₀ = Sₘ a := by
  rw [basic_add_succ, basic_add_zero]
/-- `a · 1 = a` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_mul_one (a : M) : a *ₘ o₀ = a := by
  rw [basic_mul_succ, basic_mul_zero, basic_zero_add]
/-- `1 · a = a` in every model of `BASIC`. -/
@[simp, scoped grind =] theorem basic_one_mul (a : M) : o₀ *ₘ a = a :=
  (basic_mul_comm _ _).trans (basic_mul_one a)
/-- `2 · a = a + a` in every model of `BASIC`. -/
theorem basic_two_mul (a : M) : t₀ *ₘ a = a +ₘ a := by
  rw [basic_mul_comm, basic_mul_succ, basic_mul_one]
/-- `S(x) ≠ 0` in every model of `BASIC`. -/
theorem basic_succ_ne_zero (x : M) : Sₘ x ≠ z₀ := fun h =>
  let hlt : x <ₘ z₀ := (basic_lt_iff_succ_le x z₀).mpr (h ▸ basic_le_refl _)
  hlt.2 (basic_le_antisymm hlt.1 (basic_zero_le x))
/-- `1 ≤ x ↔ x ≠ 0` in every model of `BASIC`. -/
theorem basic_one_le_iff_ne_zero (x : M) : o₀ ≤ₘ x ↔ x ≠ z₀ :=
  ⟨fun h hx => basic_succ_ne_zero (R := R) z₀ (basic_le_antisymm (hx ▸ h) (basic_zero_le _)),
   fun hx => (basic_lt_iff_succ_le z₀ x).mp ⟨basic_zero_le x, hx.symm⟩⟩
/-- `¬(x ≤ y) ↔ y < x` in every model of `BASIC`. -/
theorem basic_not_le_iff_lt (x y : M) : ¬ (x ≤ₘ y) ↔ y <ₘ x :=
  ⟨fun h => (basic_le_total (R := R) x y).elim
     (fun hyx => ⟨hyx, fun e => h (e ▸ basic_le_refl _)⟩) (absurd · h),
   fun ⟨hyx, hne⟩ hxy => hne (basic_le_antisymm hyx hxy)⟩
private lemma basic_len_double {x : M} (hx : x ≠ z₀) :
    lenₘ (t₀ *ₘ x) = Sₘ (lenₘ x) ∧ lenₘ (Sₘ (t₀ *ₘ x)) = Sₘ (lenₘ x) := by
  simpa [hx] using bx (R := R) 9 rfl ![x]
private lemma basic_one_smash_double {a : M} (ha : a ≠ z₀) :
    o₀ #ₘ (t₀ *ₘ a) = t₀ *ₘ (o₀ #ₘ a) ∧ o₀ #ₘ Sₘ (t₀ *ₘ a) = t₀ *ₘ (o₀ #ₘ a) := by
  simpa [ha] using bx (R := R) 14 rfl ![a]
private lemma basic_smash_congr_len {a b c : M} (h : lenₘ a = lenₘ b) : a #ₘ c = b #ₘ c := by
  simpa [h, Matrix.cons_val_two] using bx (R := R) 15 rfl ![a, b, c]
private lemma basic_add_le_add_iff_right (a b c : M) : a ≤ₘ b ↔ a +ₘ c ≤ₘ b +ₘ c := by
  simpa [Matrix.cons_val_two] using bx (R := R) 25 rfl ![a, b, c]
private lemma basic_mul_le_mul_iff_left {a : M} (ha : o₀ ≤ₘ a) (b c : M) :
    a *ₘ b ≤ₘ a *ₘ c ↔ b ≤ₘ c := by
  simpa [ha, Matrix.cons_val_two] using bx (R := R) 30 rfl ![a, b, c]
private lemma basic_succ_add (a b : M) : Sₘ a +ₘ b = Sₘ (a +ₘ b) := by
  rw [basic_add_comm, basic_add_succ, basic_add_comm]
/-- `a ≤ a + b` in every model of `BASIC`. -/
theorem basic_le_add_right (a b : M) : a ≤ₘ a +ₘ b := by
  have h := (basic_add_le_add_iff_right (R := R) z₀ b a).mp (basic_zero_le b)
  rwa [basic_zero_add, basic_add_comm b a] at h
private lemma basic_le_of_eq {x y : M} (h : x = y) : x ≤ₘ y :=
  Eq.subst (motive := (x ≤ₘ ·)) h (basic_le_refl x)
private lemma basic_add_right_cancel {a b c : M} (h : a +ₘ c = b +ₘ c) : a = b :=
  basic_le_antisymm ((basic_add_le_add_iff_right a b c).mpr (basic_le_of_eq h))
    ((basic_add_le_add_iff_right b a c).mpr (basic_le_of_eq h.symm))
private lemma symm_mono {op : M → M → M} (hcomm : ∀ a b, op a b = op b a)
    (hL : ∀ a b c, a ≤ₘ b → op a c ≤ₘ op b c) {a₁ a₂ b₁ b₂ : M}
    (ha : a₁ ≤ₘ a₂) (hb : b₁ ≤ₘ b₂) : op a₁ b₁ ≤ₘ op a₂ b₂ :=
  basic_le_trans (hL _ _ _ ha) (hcomm b₁ a₂ ▸ hcomm b₂ a₂ ▸ hL _ _ _ hb)
/-- Monotonicity of `+` in both arguments in every model of `BASIC`. -/
theorem basic_add_le_add {a₁ a₂ b₁ b₂ : M} (ha : a₁ ≤ₘ a₂) (hb : b₁ ≤ₘ b₂) :
    a₁ +ₘ b₁ ≤ₘ a₂ +ₘ b₂ :=
  symm_mono basic_add_comm (fun _ _ _ h => (basic_add_le_add_iff_right _ _ _).mp h) ha hb
/-- Monotonicity of `·` in both arguments in every model of `BASIC`. -/
theorem basic_mul_le_mul {a₁ a₂ b₁ b₂ : M} (ha : a₁ ≤ₘ a₂) (hb : b₁ ≤ₘ b₂) :
    a₁ *ₘ b₁ ≤ₘ a₂ *ₘ b₂ :=
  symm_mono basic_mul_comm (fun x y c hxy => by
    by_cases hc : c = z₀
    · rw [hc, basic_mul_zero, basic_mul_zero]
      exact basic_le_refl _
    · rw [basic_mul_comm x c, basic_mul_comm y c]
      exact (basic_mul_le_mul_iff_left ((basic_one_le_iff_ne_zero c).mpr hc) x y).mpr hxy) ha hb
/-- `x < 1 # x` in every model of `BASIC`. -/
theorem basic_lt_one_smash (x : M) : x <ₘ o₀ #ₘ x :=
  (basic_not_le_iff_lt (R := R) _ _).mp fun hle =>
    ((basic_lt_iff_succ_le (R := R) _ _).mpr (by
      simpa only [basic_len_smash, basic_len_one, basic_one_mul] using
        basic_len_mono (R := R) hle)).2 rfl
private lemma basic_one_smash_one : (o₀ : M) #ₘ o₀ = t₀ := by
  have h1ne : (o₀ : M) ≠ z₀ := basic_succ_ne_zero _
  have h2eq : (t₀ : M) = t₀ *ₘ o₀ := (basic_mul_one _).symm
  have hlen : lenₘ (t₀ : M) = lenₘ (o₀ : M) +ₘ lenₘ (o₀ : M) := by
    rw [h2eq, (basic_len_double h1ne).1, basic_len_one, basic_add_one]
  have h17 : (t₀ : M) #ₘ o₀ = ((o₀ : M) #ₘ o₀) *ₘ (o₀ #ₘ o₀) := by
    simpa [hlen, Matrix.cons_val_two] using bx (R := R) 16 rfl ![(t₀ : M), o₀, o₀, o₀]
  rw [basic_smash_comm t₀ o₀, h2eq, (basic_one_smash_double h1ne).1, basic_mul_comm t₀] at h17
  have h1le : o₀ ≤ₘ (o₀ : M) #ₘ o₀ := (basic_one_le_iff_ne_zero _).mpr fun h0 =>
    basic_succ_ne_zero _ (by simpa only [basic_len_smash, basic_len_zero] using congrArg lenₘ h0)
  exact basic_le_antisymm ((basic_mul_le_mul_iff_left h1le _ _).mp (basic_le_of_eq h17.symm))
    ((basic_mul_le_mul_iff_left h1le _ _).mp (basic_le_of_eq h17))
private lemma basic_half_cases {x : M} (hx : x ≠ z₀) {P : Prop}
    (he : halfₘ x ≠ z₀ → t₀ *ₘ halfₘ x = x → P) (h1 : halfₘ x = z₀ → x = o₀ → P)
    (ho : halfₘ x ≠ z₀ → Sₘ (t₀ *ₘ halfₘ x) = x → P) : P := by
  rcases (basic_half_eq_iff (R := R) x (halfₘ x)).mp rfl with hev | hod
  · exact he (fun h0 => hx ((by rwa [h0, basic_mul_zero] at hev : z₀ = x).symm)) hev
  · by_cases hb : halfₘ x = z₀
    · exact h1 hb ((by rwa [hb, basic_mul_zero] at hod : o₀ = x).symm)
    · exact ho hb hod
/-- For `x ≠ 0`, `|x| = S(|⌊x / 2⌋|)` in every model of `BASIC`. -/
theorem basic_len_eq_succ_len_half {x : M} (hx : x ≠ z₀) : lenₘ x = Sₘ (lenₘ (halfₘ x)) :=
  basic_half_cases (R := R) hx
    (fun hb hev => (congrArg lenₘ hev.symm).trans (basic_len_double hb).1)
    (fun hb h1 => by rw [hb, h1, basic_len_one, basic_len_zero])
    (fun hb hod => (congrArg lenₘ hod.symm).trans (basic_len_double hb).2)
/-- For `x ≠ 0`, `1 # x = 2 · (1 # ⌊x / 2⌋)` in every model of `BASIC`. -/
theorem basic_one_smash_eq_two_mul_half {x : M} (hx : x ≠ z₀) :
    o₀ #ₘ x = t₀ *ₘ (o₀ #ₘ halfₘ x) :=
  basic_half_cases (R := R) hx
    (fun hb hev => (congrArg (smashVal (R := R) o₀) hev.symm).trans (basic_one_smash_double hb).1)
    (fun hb h1 => by
      rw [hb, h1, basic_smash_comm o₀ z₀, basic_zero_smash, basic_mul_one]
      exact basic_one_smash_one)
    (fun hb hod => (congrArg (smashVal (R := R) o₀) hod.symm).trans (basic_one_smash_double hb).2)
/-- `⌊x / 2⌋ ≤ x` in every model of `BASIC`. -/
theorem basic_half_le (x : M) : halfₘ x ≤ₘ x := by
  rcases (basic_half_eq_iff (R := R) x (halfₘ x)).mp rfl with h | h
  · conv_rhs => rw [← h, basic_two_mul]
    exact basic_le_add_right _ _
  · conv_rhs => rw [← h]
    exact basic_le_succ_of_le (basic_two_mul (R := R) (halfₘ x) ▸ basic_le_add_right _ _)
/-- Smash monotonicity `a₁ ≤ a₂ → b₁ ≤ b₂ → a₁ # b₁ ≤ a₂ # b₂` in every model of `BASIC`. -/
theorem basic_smash_le_smash {a₁ a₂ b₁ b₂ : M} (ha : a₁ ≤ₘ a₂) (hb : b₁ ≤ₘ b₂) :
    a₁ #ₘ b₁ ≤ₘ a₂ #ₘ b₂ :=
  symm_mono basic_smash_comm (fun x y c hxy => by
    by_cases hc : lenₘ c = z₀
    · have hc0 := hc.trans basic_len_zero.symm
      rw [basic_smash_comm x c, basic_smash_congr_len hc0, basic_zero_smash,
        basic_smash_comm y c, basic_smash_congr_len hc0, basic_zero_smash]
      exact basic_le_refl _
    · by_cases heq : lenₘ x = lenₘ y
      · exact basic_smash_congr_len heq ▸ basic_le_refl _
      · refine ((basic_not_le_iff_lt _ _).mp fun hle => heq (basic_le_antisymm (basic_len_mono hxy)
          ((basic_mul_le_mul_iff_left ((basic_one_le_iff_ne_zero _).mpr hc) _ _).mp ?_))).1
        have hlen := basic_len_mono (R := R) hle
        rw [basic_len_smash, basic_len_smash, ← basic_add_one (R := R) (lenₘ y *ₘ lenₘ c),
          ← basic_add_one (R := R) (lenₘ x *ₘ lenₘ c)] at hlen
        have hmul := (basic_add_le_add_iff_right _ _ _).mpr hlen
        rwa [basic_mul_comm (lenₘ y), basic_mul_comm (lenₘ x)] at hmul) ha hb
private lemma basic_half_len_step {a m z : M} (hsm : Sₘ m ≤ₘ lenₘ a) (hlen : lenₘ z +ₘ m = lenₘ a) :
    lenₘ (halfₘ z) +ₘ Sₘ m = lenₘ a ∧ o₀ #ₘ z = t₀ *ₘ (o₀ #ₘ halfₘ z) := by
  have hz0 : z ≠ z₀ := fun hz => by
    rw [hz, basic_len_zero, basic_zero_add] at hlen
    exact ((basic_lt_iff_succ_le _ _).mpr (hlen ▸ hsm)).2 rfl
  exact ⟨by rw [basic_add_succ, ← basic_succ_add, ← basic_len_eq_succ_len_half hz0, hlen],
    basic_one_smash_eq_two_mul_half hz0⟩
private lemma basic_one_smash_eq_one_of_add_len {a z : M} (hlen : lenₘ z +ₘ lenₘ a = lenₘ a) :
    o₀ #ₘ z = o₀ := by
  have hlenz : lenₘ z = z₀ := basic_add_right_cancel (hlen.trans (basic_zero_add _).symm)
  rw [basic_smash_comm, basic_smash_congr_len (hlenz.trans basic_len_zero.symm), basic_zero_smash]
end BasicModelProps

private abbrev kVar {k n} : (ls2RelLang R).Term ((Unit ⊕ Fin (k + 1)) ⊕ Fin n) :=
  Term.var (Sum.inl (Sum.inl ()))
private abbrev aVar {k n} : (ls2RelLang R).Term ((Unit ⊕ Fin (k + 1)) ⊕ Fin n) :=
  Term.var (Sum.inl (Sum.inr 0))
private abbrev bVar {k n} (j : Fin n) : (ls2RelLang R).Term ((Unit ⊕ Fin (k + 1)) ⊕ Fin n) :=
  Term.var (Sum.inr j)
private def relabelIndAt {k n} (idx : Fin n) (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    (ls2RelLang R).BoundedFormula (Unit ⊕ Fin (k + 1)) n :=
  BoundedFormula.relabel
    (Sum.elim (fun _ : Unit => Sum.inr idx) (fun j : Fin k => Sum.inl (Sum.inr j.succ))) φ
private lemma realize_relabelIndAt {k n} {M : Type*} [(ls2RelLang R).Structure M]
    (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) (idx : Fin n) (a m : M) (p : Fin k → M)
    (xs : Fin n → M) : (relabelIndAt idx φ).Realize (Sum.elim (fun _ => m) (Fin.cons a p)) xs ↔
      φ.Realize (Sum.elim (fun _ => xs idx) p) := by
  rw [relabelIndAt, BoundedFormula.realize_relabel, Formula.Realize]
  exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
    (funext fun | .inl () => rfl | .inr _ => by simp [Fin.cons_succ]) (Subsingleton.elim _ _))
private lemma lind_le_len {i k} {M : Type*} [(ls2RelLang R).Structure M]
    [hM : M ⊨ lindRelTheory R i] (a : M) (p : Fin k → M)
    (ψ : (ls2RelLang R).Formula (Unit ⊕ Fin (k + 1))) (hψ : IsSigmaB i ψ) (P : M → Prop)
    (hreal : ∀ m, ψ.Realize (Sum.elim (fun _ => m) (Fin.cons a p)) ↔ (m ≤ₘ lenₘ a → P m))
    (h0 : P z₀) (hstep : ∀ m, Sₘ m ≤ₘ lenₘ a → P m → P (Sₘ m)) : P (lenₘ a) := by
  have : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  have hl := (realize_lindAxiom ψ).mp ((Theory.model_iff (lindRelTheory R i)).mp hM
    (lindAxiom ψ) (Set.mem_union_right _ ⟨k + 1, ψ, hψ, rfl⟩))
  exact (hreal (lenₘ a)).mp (hl (Fin.cons a p) ((hreal _).mpr fun _ => h0)
    (fun m hm => (hreal _).mpr fun hsm => hstep m hsm
      ((hreal m).mp hm (basic_le_trans (basic_le_succ_of_le (basic_le_refl m)) hsm))) a)
    (basic_le_refl _)
/-- **Buss (1986) §2.4 Theorem 6 (forward)**: `S^i_2(R) ⊨ Σ^b_i(R)-LIND` for every `i ≥ 0`. -/
theorem s2Rel_models_lind {i} {M : Type*} [(ls2RelLang R).Structure M] [hM : M ⊨ s2RelTheory R i] :
    M ⊨ lindRelTheory R i := by
  have : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  refine Theory.Model.union ‹M ⊨ basicRelTheory R› ⟨fun _ ⟨k, φ, hφ, h⟩ => ?_⟩
  rw [h, realize_lindAxiom]
  intro p h0 hstep a
  let φLen := substIndVar φ (ls2Len (Term.var (Sum.inl ()))) (Term.var ∘ Sum.inr)
  have hpind := (realize_pindAxiom φLen).mp ((Theory.model_iff (s2RelTheory R i)).mp hM
    (pindAxiom φLen) (Set.mem_union_right _ ⟨k, φLen, hφ.subst _, rfl⟩))
  simpa [φLen] using hpind p (by simpa [φLen] using h0) (fun x hx => by
    fo_simp [φLen] at hx ⊢
    by_cases hxz : x = z₀
    · rw [hxz, basic_len_zero]
      exact h0
    · rw [basic_len_eq_succ_len_half hxz]
      exact hstep _ hx) a
/-- `T^i_2(R) ⊨ Σ^b_i(R)-LIND` for every `i ≥ 0` (Buss 1986, §2.2 Proposition 1). -/
theorem t2Rel_models_lind {i} {M : Type*} [(ls2RelLang R).Structure M] [hM : M ⊨ t2RelTheory R i] :
    M ⊨ lindRelTheory R i :=
  Theory.Model.union (Theory.Model.mono hM Set.subset_union_left)
    ⟨fun _ ⟨k, φ, hφ, h⟩ => h ▸ (realize_lindAxiom φ).mpr fun p h0 hs a =>
      (realize_indAxiom φ).mp ((Theory.model_iff _).mp hM _
        (Set.mem_union_right _ ⟨k, φ, hφ, rfl⟩)) p h0 hs (lenₘ a)⟩
private def lindToPindFormula {k} (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    (ls2RelLang R).Formula (Unit ⊕ Fin (k + 1)) :=
  let w := ls2Smash (ls2Succ ls2Zero) (bVar (n := 2) 1)
  ls2LeBD kVar (ls2Len aVar) ⟹ ls2BEx aVar (ls2BEx aVar
    (((ls2Add (ls2Len (bVar 1)) kVar).bdEqual (ls2Len aVar)) ⊓ ls2LeBD (ls2Mul (bVar 0) w) aVar ⊓
     (ls2LeBD aVar (ls2Mul (ls2Succ (bVar 0)) w) ⊓ ∼(aVar.bdEqual (ls2Mul (ls2Succ (bVar 0)) w))) ⊓
     relabelIndAt (0 : Fin 2) φ))
private lemma lindToPind_step {M : Type*} [(ls2RelLang R).Structure M] [M ⊨ basicRelTheory R]
    {P : M → Prop} (hstep : ∀ x : M, P (halfₘ x) → P x) {a m y z : M}
    (hsm : Sₘ m ≤ₘ lenₘ a) (hza : z ≤ₘ a) (hlen : lenₘ z +ₘ m = lenₘ a)
    (hlo : y *ₘ (o₀ #ₘ z) ≤ₘ a) (hhi : a <ₘ Sₘ y *ₘ (o₀ #ₘ z)) (hPy : P y) :
    ∃ y' : M, y' ≤ₘ a ∧ ∃ z' : M, z' ≤ₘ a ∧ lenₘ z' +ₘ Sₘ m = lenₘ a ∧
      y' *ₘ (o₀ #ₘ z') ≤ₘ a ∧ a <ₘ Sₘ y' *ₘ (o₀ #ₘ z') ∧ P y' := by
  obtain ⟨hlen', hsmz⟩ := basic_half_len_step (R := R) hsm hlen
  let z' := halfₘ z
  let w := o₀ #ₘ z'
  have hz'a : z' ≤ₘ a := basic_le_trans (basic_half_le z) hza
  have hleW (u : M) : u ≤ₘ u *ₘ w := by
    have hw1 : o₀ ≤ₘ w := (basic_one_le_iff_ne_zero w).mpr fun hw0 => basic_succ_ne_zero _
      (by simpa only [w, basic_len_smash, basic_len_zero] using congrArg lenₘ hw0)
    simpa only [basic_mul_one] using basic_mul_le_mul (R := R) (basic_le_refl u) hw1
  have hlo2 : (t₀ *ₘ y) *ₘ w ≤ₘ a := by rwa [hsmz, basic_mul_assoc, basic_mul_comm y t₀] at hlo
  have hhi2 : a <ₘ Sₘ (Sₘ (t₀ *ₘ y)) *ₘ w := by
    rwa [hsmz, basic_mul_assoc, basic_mul_comm (Sₘ y) t₀, basic_two_mul,
      basic_add_succ, basic_succ_add, ← basic_two_mul] at hhi
  by_cases hmid : Sₘ (t₀ *ₘ y) *ₘ w ≤ₘ a
  · refine ⟨Sₘ (t₀ *ₘ y), basic_le_trans (hleW _) hmid, z', hz'a, hlen', hmid, hhi2, hstep _ ?_⟩
    rwa [(basic_half_eq_iff (R := R) _ y).mpr (Or.inr rfl)]
  · refine ⟨t₀ *ₘ y, basic_le_trans (hleW _) hlo2, z', hz'a, hlen', hlo2,
      (basic_not_le_iff_lt _ _).mp hmid, hstep _ ?_⟩
    rwa [(basic_half_eq_iff (R := R) _ y).mpr (Or.inl rfl)]
/-- **Buss (1986) §2.4 Theorem 6 (converse)**: `BASIC + Σ^b_{i+1}-LIND ⊨ Σ^b_{i+1}-PIND`. -/
theorem lindRel_models_pind {i} {M : Type*} [(ls2RelLang R).Structure M]
    [hM : M ⊨ lindRelTheory R (i + 1)] : M ⊨ s2RelTheory R (i + 1) := by
  have : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  refine Theory.Model.union ‹M ⊨ basicRelTheory R› ⟨fun _ ⟨k, φ, hφ, h⟩ => ?_⟩
  rw [h, realize_pindAxiom]
  intro p h0 hstep a
  obtain ⟨y, _, z, _, hlen, hlo, hhi, hPy⟩ := lind_le_len a p (lindToPindFormula φ)
    (.imp (.rel _ _) (.bEx _ (.bEx _ (.inf (.inf (.inf (.equal _ _) (.rel _ _))
      (.inf (.rel _ _) (.not (.equal _ _)))) (hφ.relabel _)))))
    (fun m => ∃ y : M, y ≤ₘ a ∧ ∃ z : M, z ≤ₘ a ∧ lenₘ z +ₘ m = lenₘ a ∧
      y *ₘ (o₀ #ₘ z) ≤ₘ a ∧ a <ₘ Sₘ y *ₘ (o₀ #ₘ z) ∧ φ.Realize (Sum.elim (fun _ => y) p))
    (fun m => by
      rw [Formula.Realize]
      fo_simp [lindToPindFormula, ltRel, Fin.cons_zero, snoc_zero, Fin.snoc_last,
        realize_relabelIndAt, and_assoc])
    ⟨z₀, basic_zero_le a, a, basic_le_refl a, basic_add_zero _,
      (basic_zero_mul (R := R) (o₀ #ₘ a)).symm ▸ basic_zero_le a,
      (basic_one_mul (R := R) (o₀ #ₘ a)).symm ▸ basic_lt_one_smash a, h0⟩
    (fun _ hsm ⟨_, _, _, hza, hlen, hlo, hhi, hPy⟩ =>
      lindToPind_step (P := fun x => φ.Realize (Sum.elim (fun _ => x) p))
        hstep hsm hza hlen hlo hhi hPy)
  rw [basic_one_smash_eq_one_of_add_len hlen, basic_mul_one] at hlo hhi
  have hay : a ≤ₘ y := by_contra fun hna => hhi.2 (basic_le_antisymm hhi.1
    ((basic_lt_iff_succ_le (R := R) y a).mp ((basic_not_le_iff_lt (R := R) a y).mp hna)))
  rwa [basic_le_antisymm hlo hay] at hPy
/-- Equivalence `S^{i+1}_2(R) ↔ BASIC + Σ^b_{i+1}(R)-LIND` (Buss 1986, §2.4 Theorem 6). -/
theorem pind_iff_lind {i} {M : Type*} [(ls2RelLang R).Structure M] :
    M ⊨ s2RelTheory R (i + 1) ↔ M ⊨ lindRelTheory R (i + 1) :=
  ⟨fun _ => s2Rel_models_lind, fun _ => lindRel_models_pind⟩
/-- `S^i_2(R) ≤ T^i_2(R)` for every `i ≥ 1`. -/
theorem t2Rel_models_s2Rel {i} {M : Type*} [(ls2RelLang R).Structure M]
    [M ⊨ t2RelTheory R (i + 1)] : M ⊨ s2RelTheory R (i + 1) :=
  have : M ⊨ lindRelTheory R (i + 1) := t2Rel_models_lind
  lindRel_models_pind
private def jumpFormula {k} (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)) :
    (ls2RelLang R).Formula (Unit ⊕ Fin (k + 1)) :=
  ls2LeBD kVar (ls2Len aVar) ⟹ ls2BEx aVar (ls2BEx aVar (ls2BEx aVar
    (((ls2Add (ls2Len (bVar 2)) kVar).bdEqual (ls2Len aVar)) ⊓ ls2LeBD (bVar 0) (bVar 1) ⊓
     ls2LeBD (bVar 1) (ls2Add (bVar 0) (ls2Smash (ls2Succ ls2Zero) (bVar 2))) ⊓
     relabelIndAt (0 : Fin 3) φ ⊓ ∼(relabelIndAt (1 : Fin 3) φ))))
private lemma jump_step {M : Type*} [(ls2RelLang R).Structure M] [M ⊨ basicRelTheory R]
    {P : M → Prop} {a m x y z : M} (hsm : Sₘ m ≤ₘ lenₘ a) (hxa : x ≤ₘ a) (hya : y ≤ₘ a)
    (hza : z ≤ₘ a) (hlen : lenₘ z +ₘ m = lenₘ a) (hxy : x ≤ₘ y) (hyw : y ≤ₘ x +ₘ (o₀ #ₘ z))
    (hPx : P x) (hnPy : ¬ P y) :
    ∃ x' : M, x' ≤ₘ a ∧ ∃ y' : M, y' ≤ₘ a ∧ ∃ z' : M, z' ≤ₘ a ∧ lenₘ z' +ₘ Sₘ m = lenₘ a ∧
      x' ≤ₘ y' ∧ y' ≤ₘ x' +ₘ (o₀ #ₘ z') ∧ P x' ∧ ¬ P y' := by
  obtain ⟨hlen', hsmz⟩ := basic_half_len_step (R := R) hsm hlen
  let z' := halfₘ z
  let w := o₀ #ₘ z'
  have hz'a : z' ≤ₘ a := basic_le_trans (basic_half_le z) hza
  have hy2 : y ≤ₘ (x +ₘ w) +ₘ w := by rwa [hsmz, basic_two_mul, basic_add_assoc] at hyw
  rcases basic_le_total (R := R) (x +ₘ w) y with hmid | hmid
  · exact ⟨x, hxa, y, hya, z', hz'a, hlen', hxy, hmid, hPx, hnPy⟩
  · by_cases hPm : P (x +ₘ w)
    · exact ⟨x +ₘ w, basic_le_trans hmid hya, y, hya, z', hz'a, hlen', hmid, hy2, hPm, hnPy⟩
    · exact ⟨x, hxa, x +ₘ w, basic_le_trans hmid hya, z', hz'a, hlen', basic_le_add_right x w,
        basic_le_refl _, hPx, hPm⟩
/-- `T^i_2(R) ≤ S^{i+1}_2(R)` for every `i ≥ 0`. -/
theorem s2Rel_succ_models_t2Rel {i} {M : Type*} [(ls2RelLang R).Structure M]
    [hM : M ⊨ s2RelTheory R (i + 1)] : M ⊨ t2RelTheory R i := by
  have : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  have : M ⊨ lindRelTheory R (i + 1) := s2Rel_models_lind
  refine Theory.Model.union ‹M ⊨ basicRelTheory R› ⟨fun _ ⟨k, φ, hφ, h⟩ => ?_⟩
  rw [h, realize_indAxiom]
  intro p h0 hstep a
  by_contra hna
  obtain ⟨x, _, y, _, z, _, hlen, hxy, hyw, hPx, hnPy⟩ := lind_le_len a p (jumpFormula φ)
    (.imp (.rel _ _) (.bEx _ (.bEx _ (.bEx _
      (.inf (.inf (.inf (.inf (.equal _ _) (.rel _ _)) (.rel _ _)) (hφ.of_succ.relabel _))
        (.of_flip (.not (hφ.relabel _))))))))
    (fun m => ∃ x : M, x ≤ₘ a ∧ ∃ y : M, y ≤ₘ a ∧ ∃ z : M, z ≤ₘ a ∧ lenₘ z +ₘ m = lenₘ a ∧
      x ≤ₘ y ∧ y ≤ₘ x +ₘ (o₀ #ₘ z) ∧ φ.Realize (Sum.elim (fun _ => x) p) ∧
      ¬ φ.Realize (Sum.elim (fun _ => y) p))
    (fun m => by
      rw [Formula.Realize]
      fo_simp [jumpFormula, Fin.cons_zero, snoc_zero, snoc_one, Fin.snoc_last,
        realize_relabelIndAt, and_assoc])
    ⟨z₀, basic_zero_le a, a, basic_le_refl a, a, basic_le_refl a, basic_add_zero _,
      basic_zero_le a, (basic_zero_add (R := R) (o₀ #ₘ a)).symm ▸ (basic_lt_one_smash a).1, h0, hna⟩
    (fun _ hsm ⟨_, hxa, _, hya, _, hza, hlen, hxy, hyw, hPx, hnPy⟩ =>
      jump_step (P := fun u => φ.Realize (Sum.elim (fun _ => u) p))
        hsm hxa hya hza hlen hxy hyw hPx hnPy)
  rw [basic_one_smash_eq_one_of_add_len hlen, basic_add_one] at hyw
  by_cases heq : x = y
  · exact hnPy (heq ▸ hPx)
  · exact hnPy (basic_le_antisymm ((basic_lt_iff_succ_le x y).mp ⟨hxy, heq⟩) hyw ▸ hstep x hPx)
private lemma t2Rel_exists_pred {i} {M : Type*} [(ls2RelLang R).Structure M]
    [hM : M ⊨ t2RelTheory R (i + 1)] {y : M} (hy : y ≠ z₀) : ∃ u : M, u ≤ₘ y ∧ Sₘ u = y := by
  have : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  let vX {n} : (ls2RelLang R).Term ((Unit ⊕ Fin 0) ⊕ Fin n) := Term.var (Sum.inl (Sum.inl ()))
  let φ : (ls2RelLang R).Formula (Unit ⊕ Fin 0) :=
    vX.bdEqual ls2Zero ⊔ ls2BEx vX ((ls2Succ (Term.var (Sum.inr 0))).bdEqual vX)
  have hreal (z : M) : φ.Realize (Sum.elim (fun _ => z) Fin.elim0) ↔
      z = z₀ ∨ ∃ u : M, u ≤ₘ z ∧ Sₘ u = z := by
    rw [Formula.Realize]
    fo_simp [φ, vX, Fin.snoc_last]
  have hind := (realize_indAxiom φ).mp ((Theory.model_iff (t2RelTheory R (i + 1))).mp hM
    (indAxiom φ) (Set.mem_union_right _ ⟨0, φ, .sup (.equal _ _) (.bEx _ (.equal _ _)), rfl⟩))
  exact ((hreal y).mp (hind Fin.elim0 ((hreal _).mpr (Or.inl rfl))
    (fun k _ => (hreal _).mpr (Or.inr ⟨k, basic_le_succ_of_le (basic_le_refl k), rfl⟩))
      y)).resolve_left hy
/-- **Buss (1986) §2.3 Theorem 5**: `T^i_2(R) ⊨ Π^b_i(R)-IND` for every `i ≥ 0`. -/
theorem t2Rel_models_piB_ind {i k} {M : Type*} [(ls2RelLang R).Structure M]
    [hM : M ⊨ t2RelTheory R i] (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k))
    (hφ : IsPiB i φ) : M ⊨ indAxiom φ := by
  cases i with
  | zero =>
    exact (Theory.model_iff (t2RelTheory R 0)).mp hM _
      (Set.mem_union_right _ ⟨k, φ, hφ.flip_zero, rfl⟩)
  | succ i =>
    have : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
    rw [realize_indAxiom]
    intro p h0 hstep a
    by_contra hna
    let ψ : (ls2RelLang R).Formula (Unit ⊕ Fin (k + 1)) :=
      ls2BEx aVar ((ls2Add kVar (bVar 0)).bdEqual aVar ⊓ ∼(relabelIndAt (0 : Fin 1) φ))
    have hreal (m : M) : ψ.Realize (Sum.elim (fun _ => m) (Fin.cons a p)) ↔
        ∃ u : M, u ≤ₘ a ∧ m +ₘ u = a ∧ ¬ φ.Realize (Sum.elim (fun _ => u) p) := by
      rw [Formula.Realize]
      fo_simp [ψ, Fin.cons_zero, Fin.snoc_last, realize_relabelIndAt]
    have hind := (realize_indAxiom ψ).mp ((Theory.model_iff (t2RelTheory R (i + 1))).mp hM
      (indAxiom ψ) (Set.mem_union_right _
        ⟨k + 1, ψ, .bEx _ (.inf (.equal _ _) (.not (hφ.relabel _))), rfl⟩))
    obtain ⟨u, _, hau, hnu⟩ := (hreal a).mp (hind (Fin.cons a p)
      ((hreal _).mpr ⟨a, basic_le_refl a, basic_zero_add a, hna⟩)
      (fun m hm => (hreal _).mpr (by
        obtain ⟨u, hua, hmu, hnu⟩ := (hreal m).mp hm
        obtain ⟨v, hvu, hsv⟩ := t2Rel_exists_pred (i := i) (y := u) (fun h => hnu (h ▸ h0))
        exact ⟨v, basic_le_trans hvu hua, by rw [basic_succ_add, ← basic_add_succ, hsv, hmu],
          fun hv => hnu (hsv ▸ hstep v hv)⟩)) a)
    exact hnu (basic_add_right_cancel (R := R) (a := u) (b := z₀) (c := a)
      (by rw [basic_add_comm u a, hau, basic_zero_add]) ▸ h0)
/-- `S^i_2(R) ⊨ Σ^b_i(R)-LMAX` for every `i ≥ 0`. -/
theorem s2Rel_models_lmax {i} {M : Type*} [(ls2RelLang R).Structure M] [hM : M ⊨ s2RelTheory R i] :
    M ⊨ lmaxRelTheory R i := by
  have : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  have : M ⊨ lindRelTheory R i := s2Rel_models_lind
  refine Theory.Model.union ‹M ⊨ basicRelTheory R› ⟨fun _ ⟨k, φ, hφ, h⟩ => ?_⟩
  rw [h, realize_lmaxAxiom]
  intro a p ⟨x₀, hx₀len, hφx₀⟩
  by_contra hno
  let χ : (ls2RelLang R).Formula (Unit ⊕ Fin (k + 1)) := ls2LeBD kVar (ls2Len aVar) ⟹
    ls2SBEx aVar (ls2LeBD kVar (bVar 0) ⊓ relabelIndAt (0 : Fin 1) φ)
  obtain ⟨u, hulen, hlau, hφu⟩ := lind_le_len a p χ
    (.imp (.rel _ _) (.sbEx _ (.inf (.rel _ _) (hφ.relabel _))))
    (fun m => ∃ u : M, u ≤ₘ lenₘ a ∧ m ≤ₘ u ∧ φ.Realize (Sum.elim (fun _ => u) p))
    (fun m => by
      rw [Formula.Realize]
      fo_simp [χ, Fin.cons_zero, Fin.snoc_last, realize_relabelIndAt])
    ⟨x₀, hx₀len, basic_zero_le x₀, hφx₀⟩
    (fun m _ ⟨u, hulen, hmu, hφu⟩ => by
      by_cases heq : m = u
      · subst heq
        obtain ⟨y, hylen, hmy, hφy⟩ :
            ∃ y : M, y ≤ₘ lenₘ a ∧ m <ₘ y ∧ φ.Realize (Sum.elim (fun _ => y) p) :=
          by_contra fun hall => hno ⟨m, hulen, hφu, fun y hy hmy hφy => hall ⟨y, hy, hmy, hφy⟩⟩
        exact ⟨y, hylen, (basic_lt_iff_succ_le m y).mp hmy, hφy⟩
      · exact ⟨u, hulen, (basic_lt_iff_succ_le m u).mp ⟨hmu, heq⟩, hφu⟩)
  exact hno ⟨u, hulen, hφu, fun y hylen hlt _ =>
    hlt.2 (basic_le_antisymm hlt.1 (basic_le_antisymm hulen hlau ▸ hylen))⟩
end ModelBootstrapping

end

-- Non-vacuity witness: standard ℕ models S^1_2 and T^1_2 simultaneously.
example :
    @Theory.Model ls2Lang ℕ natLS2Structure (s2Theory 1) ∧
    @Theory.Model ls2Lang ℕ natLS2Structure (t2Theory 1) :=
  ⟨nat_models_s2Theory 1, nat_models_t2Theory 1⟩

end Cslib.Logic.BoundedArithmetic.SingleSorted
