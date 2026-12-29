/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.ModelTheory.Semantics

/-!
# Syntactic base-relation polarity for first-order formulas

Given a first-order language `L` and a predicate `P : ∀ {n}, L.Relations n → Prop` selecting a
subset of base-vocabulary relation symbols (such as graph adjacency and monotone oracle bits),
`Cslib.Logic.FO.RelPolarityOk P φ pos` asserts that every occurrence of a relation in `P` inside
the bounded formula `φ` lies at polarity `pos` (`true` for positive, `false` for negative).
Relations outside `P` and equalities may occur at arbitrary polarity.

This complements `Cslib.Logic.FO.Operator.Formula.checkPolarity`, which tracks operator-bound
relation variables (`RelVar Γ k`) and treats embedded base-language formulas `.ofFO _` as opaque.

The main semantic result (`realize_mono_of_isPositiveIn`) proves that any formula positive in `P`
is preserved whenever an `L`-structure on `M` enlarges the relations in `P` while keeping all
function symbols and all relations outside `P` unchanged.

## Main definitions

* `Cslib.Logic.FO.RelPolarityOk`: syntactic polarity check for base-language relations in `P`.
* `Cslib.Logic.FO.IsPositiveIn`: shorthand for `RelPolarityOk P φ true`.

## Main results

* `Cslib.Logic.FO.relPolarityOk_bot`, `Cslib.Logic.FO.relPolarityOk_top`,
  `Cslib.Logic.FO.relPolarityOk_not`, `Cslib.Logic.FO.relPolarityOk_inf`,
  `Cslib.Logic.FO.relPolarityOk_sup`, `Cslib.Logic.FO.relPolarityOk_ex`: polarity rules for
  derived first-order connectives.
* `Cslib.Logic.FO.realize_mono_of_relPolarityOk`,
  `Cslib.Logic.FO.realize_mono_of_isPositiveIn`: semantic monotonicity and antitonicity under
  structure extensions that enlarge only relations in `P`.
-/

public section

universe u v w z

namespace Cslib.Logic.FO

open FirstOrder Language

variable {L : Language.{u, v}}

/-- `RelPolarityOk P φ pos` holds when every occurrence of a relation symbol satisfying `P` in `φ`
appears at polarity `pos` (`true` = positive, `false` = negative). Relations outside `P` and
equalities may appear at either polarity. -/
@[expose]
def RelPolarityOk (P : ∀ {n : ℕ}, L.Relations n → Prop) {α : Type w} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Bool → Prop
  | _, .falsum, _ => True
  | _, .equal _ _, _ => True
  | _, .rel r _, pos => P r → pos = true
  | _, .imp φ ψ, pos => RelPolarityOk P φ (!pos) ∧ RelPolarityOk P ψ pos
  | _, .all φ, pos => RelPolarityOk P φ pos

/-- A bounded first-order formula is positive in the relations `P` when every relation in `P`
occurs only under an even number of negations / implication antecedents. -/
@[expose]
def IsPositiveIn (P : ∀ {n : ℕ}, L.Relations n → Prop) {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) : Prop :=
  RelPolarityOk P φ true

section Connectives

variable {P : ∀ {n : ℕ}, L.Relations n → Prop} {α : Type w} {n : ℕ}

/-- `⊥` satisfies `RelPolarityOk` at every polarity. -/
@[simp]
theorem relPolarityOk_bot (pos : Bool) :
    RelPolarityOk P (⊥ : L.BoundedFormula α n) pos :=
  trivial

/-- `⊤` satisfies `RelPolarityOk` at every polarity. -/
@[simp]
theorem relPolarityOk_top (pos : Bool) :
    RelPolarityOk P (⊤ : L.BoundedFormula α n) pos :=
  ⟨trivial, trivial⟩

/-- Negation flips polarity. -/
@[simp]
theorem relPolarityOk_not {pos : Bool} {φ : L.BoundedFormula α n} :
    RelPolarityOk P φ.not pos ↔ RelPolarityOk P φ (!pos) :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- Conjunction preserves polarity in both conjuncts. -/
@[simp]
theorem relPolarityOk_inf {pos : Bool} {φ ψ : L.BoundedFormula α n} :
    RelPolarityOk P (φ ⊓ ψ) pos ↔ RelPolarityOk P φ pos ∧ RelPolarityOk P ψ pos := by
  change RelPolarityOk P (φ.imp ψ.not).not pos ↔ _
  cases pos <;> simp [RelPolarityOk]

/-- Disjunction preserves polarity in both disjuncts. -/
@[simp]
theorem relPolarityOk_sup {pos : Bool} {φ ψ : L.BoundedFormula α n} :
    RelPolarityOk P (φ ⊔ ψ) pos ↔ RelPolarityOk P φ pos ∧ RelPolarityOk P ψ pos := by
  change RelPolarityOk P (φ.not.imp ψ) pos ↔ _
  cases pos <;> simp [RelPolarityOk]

/-- Existential quantification preserves polarity. -/
@[simp]
theorem relPolarityOk_ex {pos : Bool} {φ : L.BoundedFormula α (n + 1)} :
    RelPolarityOk P φ.ex pos ↔ RelPolarityOk P φ pos := by
  cases pos <;> simp [RelPolarityOk]

end Connectives

section Monotonicity

variable {M : Type z}

/-- **Polarity monotonicity/antitonicity.** If `S₁` and `S₂` interpret all function symbols and
all relations outside `P` identically, and `S₁.RelMap r ≤ S₂.RelMap r` for all `r` satisfying `P`,
then `RelPolarityOk P φ pos` implies preservation in the direction of `pos`. -/
theorem realize_mono_of_relPolarityOk {P : ∀ {n : ℕ}, L.Relations n → Prop}
    (S₁ S₂ : L.Structure M)
    (hfun : ∀ {k : ℕ} (f : L.Functions k) (x : Fin k → M), S₁.funMap f x = S₂.funMap f x)
    (hmono : ∀ {k : ℕ} (r : L.Relations k), P r → ∀ x, S₁.RelMap r x → S₂.RelMap r x)
    (hfixed : ∀ {k : ℕ} (r : L.Relations k), ¬ P r → ∀ x, S₁.RelMap r x ↔ S₂.RelMap r x)
    {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) (pos : Bool)
    (hok : RelPolarityOk P φ pos) (v : α → M) (xs : Fin n → M) :
    (pos = true →
      @BoundedFormula.Realize L M S₁ α n φ v xs →
      @BoundedFormula.Realize L M S₂ α n φ v xs) ∧
    (pos = false →
      @BoundedFormula.Realize L M S₂ α n φ v xs →
      @BoundedFormula.Realize L M S₁ α n φ v xs) := by
  let idHom : @Language.Hom L M M S₁ S₂ :=
    @Language.Hom.mk L M M S₁ S₂ id (fun fn x => hfun fn x) fun r x hx => by
      by_cases hP : P r
      · exact hmono r hP x hx
      · exact (hfixed r hP x).mp hx
  have hterm : ∀ {β : Type w} (w : β → M) (t : L.Term β),
      @Term.realize L M S₁ β w t = @Term.realize L M S₂ β w t := fun w t =>
    (@HomClass.realize_term L M M S₁ S₂ _ (@Language.Hom L M M S₁ S₂) _ _ idHom t w).symm
  induction φ generalizing pos with
  | falsum => exact ⟨fun _ h => h, fun _ h => h⟩
  | equal t₁ t₂ =>
    have ht₁ := hterm (Sum.elim v xs) t₁
    have ht₂ := hterm (Sum.elim v xs) t₂
    exact ⟨fun _ h => by
      change @Term.realize L M S₁ _ _ t₁ = @Term.realize L M S₁ _ _ t₂ at h
      change @Term.realize L M S₂ _ _ t₁ = @Term.realize L M S₂ _ _ t₂
      rw [← ht₁, ← ht₂]; exact h,
      fun _ h => by
      change @Term.realize L M S₂ _ _ t₁ = @Term.realize L M S₂ _ _ t₂ at h
      change @Term.realize L M S₁ _ _ t₁ = @Term.realize L M S₁ _ _ t₂
      rw [ht₁, ht₂]; exact h⟩
  | rel r ts =>
    have hts : (fun i => @Term.realize L M S₁ _ (Sum.elim v xs) (ts i)) =
        (fun i => @Term.realize L M S₂ _ (Sum.elim v xs) (ts i)) :=
      funext fun i => hterm (Sum.elim v xs) (ts i)
    by_cases hP : P r
    · have hpos : pos = true := hok hP
      subst hpos
      refine ⟨fun _ h => ?_, fun h => Bool.noConfusion h⟩
      change S₁.RelMap r (fun i => @Term.realize L M S₁ _ (Sum.elim v xs) (ts i)) at h
      change S₂.RelMap r (fun i => @Term.realize L M S₂ _ (Sum.elim v xs) (ts i))
      rw [← hts]
      exact hmono r hP _ h
    · refine ⟨fun _ h => ?_, fun _ h => ?_⟩
      · change S₁.RelMap r (fun i => @Term.realize L M S₁ _ (Sum.elim v xs) (ts i)) at h
        change S₂.RelMap r (fun i => @Term.realize L M S₂ _ (Sum.elim v xs) (ts i))
        rw [← hts]
        exact (hfixed r hP _).mp h
      · change S₂.RelMap r (fun i => @Term.realize L M S₂ _ (Sum.elim v xs) (ts i)) at h
        change S₁.RelMap r (fun i => @Term.realize L M S₁ _ (Sum.elim v xs) (ts i))
        rw [hts]
        exact (hfixed r hP _).mpr h
  | imp φ ψ ihφ ihψ =>
    have ihφ' := ihφ (!pos) hok.1 xs
    have ihψ' := ihψ pos hok.2 xs
    cases pos
    · exact ⟨fun h => Bool.noConfusion h,
        fun _ h2 h1 => ihψ'.2 rfl (h2 (ihφ'.1 rfl h1))⟩
    · exact ⟨fun _ h1 h2 => ihψ'.1 rfl (h1 (ihφ'.2 rfl h2)),
        fun h => Bool.noConfusion h⟩
  | all φ ih =>
    refine ⟨fun hpos hall a => ?_, fun hpos hall a => ?_⟩
    · exact (ih pos hok (Fin.snoc xs a)).1 hpos (hall a)
    · exact (ih pos hok (Fin.snoc xs a)).2 hpos (hall a)

/-- Any formula positive in `P` is monotone when enlarging relations in `P` while fixing all
functions and all relations outside `P`. -/
theorem realize_mono_of_isPositiveIn {P : ∀ {n : ℕ}, L.Relations n → Prop}
    (S₁ S₂ : L.Structure M)
    (hfun : ∀ {k : ℕ} (f : L.Functions k) (x : Fin k → M), S₁.funMap f x = S₂.funMap f x)
    (hmono : ∀ {k : ℕ} (r : L.Relations k), P r → ∀ x, S₁.RelMap r x → S₂.RelMap r x)
    (hfixed : ∀ {k : ℕ} (r : L.Relations k), ¬ P r → ∀ x, S₁.RelMap r x ↔ S₂.RelMap r x)
    {α : Type w} {φ : L.Formula α} (hφ : IsPositiveIn P φ) (v : α → M)
    (h : @Formula.Realize L M S₁ α φ v) :
    @Formula.Realize L M S₂ α φ v :=
  (realize_mono_of_relPolarityOk S₁ S₂ hfun hmono hfixed φ true hφ v default).1 rfl h

end Monotonicity

end Cslib.Logic.FO
