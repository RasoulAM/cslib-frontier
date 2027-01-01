/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Paraconsistent.TruthValue
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Infinite-Valued and Finite-Valued Many-Valued and Paraconsistent Propositional Logics

This module formalizes the propositional syntax, semantics, finite-domain reduction, decidability,
and Dugundji-style pigeonhole separation hierarchy for propositional logics evaluated in
`Cslib.Logic.Paraconsistent.TruthValue` [Kleene1952], [Dunn1976], [Priest1979], [Dugundji1940].

Two canonical designated-value choices give distinct consequence relations on `TruthValue ι`:
* **Single-designated matrix (`LogicalMatrix.truthValue ι`, `designated = {.det true}`, inducing
  `Formula.Valid ι`)**: when `ι` is empty this collapses to classical two-valued logic; when
  `ι = Unit` it agrees on the `{neg, conj, disj}` fragment with Kleene's strong three-valued matrix
  `K₃` [Kleene1952, Section 64], extending it with `top`, classical two-valued equality `eqv`
  (which defines truth-determinacy `box`/`detOp`, determinate falsity `eqv p bot`, and
  classical/exclusion negation `neg (box p)`, equivalently `eqv (box p) bot`, none expressible in
  `K₃`), and `iff`.
  At the semantic consequence level (`LogicalMatrix.Entails`), this matrix is **explosive** for
  every `ι` (`{p, ¬p} ⊨ q` and `{p ∧ ¬p} ⊨ q` hold vacuously) and **paracomplete** whenever `ι` is
  nonempty (`a ∨ ¬a` is not valid). Although the object-language implication formulas
  `(a ∧ ¬a) ⇒ b` and `(a ∧ ¬a) → b` fail `Formula.Valid ι` for nonempty `ι`, that failure reflects
  the absence of a Deduction Theorem for `imp`/`gimp` under `designated = {.det true}`, not
  consequence-level paraconsistency.
* **Paraconsistent matrix (`LogicalMatrix.paraconsistentTruthValue ι`,
  `designated = {v | v ≠ .det false}`)**: at `ι = Unit`, this agrees on the `{neg, conj, disj}`
  fragment with Priest's three-valued Logic of Paradox `LP` [Priest1979, Section III], extending it
  with `top`, classical two-valued equality `eqv` (which defines classical negation `eqv p bot` and
  truth-determinacy `box`/`detOp`, neither expressible in `LP`), and `iff`, and generalizing to
  arbitrary indeterminate domains `ι`. Whenever `ι` is nonempty, indeterminate values behave as
  truth-value gluts (both `indet x` and `neg (indet x)` are designated), so semantic consequence is
  genuinely **paraconsistent** (`{a, ¬a} ⊭ b` and `{a ∧ ¬a} ⊭ b` for `a ≠ b`), while the Law of
  Excluded Middle `p ∨ ¬p` is valid for every `ι`.

Under `Formula.Valid ι`, every formula `φ` depends on at most `φ.atoms.card` indeterminate values,
reducing validity over any domain admitting `φ.atoms.card` indeterminate elements to the finite
`(φ.atoms.card + 2)`-valued logic over `Fin φ.atoms.card`. Consequently, all infinite indeterminate
domains validate the exact same set of formulas and infinite-valued validity is decidable.
Conversely, following Dugundji [Dugundji1940], a family of pigeonhole formulas separates every pair
of distinct finite cardinalities, and Dugundji's substitution-pigeonhole argument shows that over
any infinite atom type the infinite-valued logic has no finite characteristic `LogicalMatrix` (for
any finite carrier, designated set, and interpretations of the five primitive connectives).

## Main definitions

* `Cslib.Logic.Paraconsistent.Formula`: propositional formulas over atom type `α` with primitive
  connectives `atom`, `top`, `neg`, `conj`, `eqv`, and `iff`, and derived connectives `bot`,
  `disj`, `imp`, `gimp`, `box`, `cconj`, `cdisj`, `detOp`, and `indetOp`.
* `Cslib.Logic.Paraconsistent.Formula.atoms`: finite set of atoms occurring in a formula.
* `Cslib.Logic.Paraconsistent.Formula.mapAtoms`: uniform atom renaming on formulas.
* `Cslib.Logic.Paraconsistent.Formula.eval`: evaluation in `TruthValue ι`.
* `Cslib.Logic.Paraconsistent.Formula.Valid`, `Cslib.Logic.Paraconsistent.Formula.ValidIn`:
  single-designated validity (`eval v φ = .det true`) over `TruthValue ι` and over a restricted
  subdomain `TruthValue.domain U`.
* `Cslib.Logic.Paraconsistent.Formula.pigeonholeFormula`,
  `Cslib.Logic.Paraconsistent.Formula.natPigeonholeFormula`: pigeonhole separation formulas
  asserting that among `n` indeterminate atoms some two distinct atoms share the same value.
* `Cslib.Logic.Paraconsistent.LogicalMatrix`: general logical matrix `(M, designated, top, neg,
  conj, eqv, iff)` over an arbitrary carrier `M`, with evaluation `LogicalMatrix.eval`, validity
  `LogicalMatrix.Valid`, semantic consequence `LogicalMatrix.Entails`, single-designated instance
  `LogicalMatrix.truthValue`, and paraconsistent instance `LogicalMatrix.paraconsistentTruthValue`.

## Main results

* `Cslib.Logic.Paraconsistent.Formula.eval_congr`,
  `Cslib.Logic.Paraconsistent.Formula.eval_map_of_injective`,
  `Cslib.Logic.Paraconsistent.Formula.Valid.of_injective`,
  `Cslib.Logic.Paraconsistent.Formula.valid_iff_of_equiv`: coincidence, functoriality along
  injections, contravariance, and bijection invariance of validity.
* `Cslib.Logic.Paraconsistent.Formula.valid_empty_imp_explosion`,
  `Cslib.Logic.Paraconsistent.Formula.valid_empty_gimp_explosion`,
  `Cslib.Logic.Paraconsistent.Formula.not_valid_imp_explosion_of_nonempty`,
  `Cslib.Logic.Paraconsistent.Formula.not_valid_gimp_explosion_of_nonempty`,
  `Cslib.Logic.Paraconsistent.Formula.not_valid_em_of_nonempty`: classical implication explosion
  for empty `ι`, failure of object-language implication explosion and paracompleteness (failure
  of excluded middle) for every nonempty `ι` under single-designated `Formula.Valid`.
* `Cslib.Logic.Paraconsistent.LogicalMatrix.truthValue_entails_explosion`,
  `Cslib.Logic.Paraconsistent.LogicalMatrix.truthValue_entails_conj_explosion`,
  `Cslib.Logic.Paraconsistent.LogicalMatrix.paraconsistentTruthValue_valid_em`, and (in
  `Cslib.Logic.Paraconsistent.LogicalMatrix`)
  `not_paraconsistentTruthValue_entails_explosion_of_nonempty` and
  `not_paraconsistentTruthValue_entails_conj_explosion_of_nonempty`: consequence-level
  explosiveness of `truthValue ι` versus genuine consequence-level paraconsistency and excluded
  middle for `paraconsistentTruthValue ι`.
* `Cslib.Logic.Paraconsistent.Formula.valid_of_embedding_atoms`,
  `Cslib.Logic.Paraconsistent.Formula.valid_iff_of_card_le`,
  `Cslib.Logic.Paraconsistent.Formula.valid_nat_iff_fin`,
  `Cslib.Logic.Paraconsistent.Formula.valid_iff_of_infinite`: finite-domain reduction and
  invariance across all infinite indeterminate domains.
* `Cslib.Logic.Paraconsistent.Formula.decidableValidOfFintype`,
  `Cslib.Logic.Paraconsistent.Formula.decidableValidNat`,
  `Cslib.Logic.Paraconsistent.Formula.decidableValidOfInfinite`: decidability of validity over
  finite and infinite indeterminate domains.
* `Cslib.Logic.Paraconsistent.Formula.valid_pigeonholeFormula_iff_card_lt`,
  `Cslib.Logic.Paraconsistent.Formula.valid_fin_eq_iff`,
  `Cslib.Logic.Paraconsistent.Formula.valid_fin_strict_hierarchy`,
  `Cslib.Logic.Paraconsistent.LogicalMatrix.valid_existsDistinctEqv`,
  `Cslib.Logic.Paraconsistent.Formula.valid_ne_logicalMatrix_valid`,
  `Cslib.Logic.Paraconsistent.Formula.valid_ne_valid_of_infinite_finite`,
  `Cslib.Logic.Paraconsistent.Formula.valid_ne_validIn_of_finite`: strict separation hierarchy of
  finite-valued logics, Dugundji's pigeonhole forcing lemma for sound finite logical matrices,
  absence of any finite characteristic `LogicalMatrix` for the infinite-valued logic over an
  infinite atom type, and separation from every finite `TruthValue` algebra and finite subdomain.

## References

* [J. Dugundji, *Note on a Property of Matrices for Lewis and Langford's Calculi of
  Propositions*][Dugundji1940]
* [J. M. Dunn, *Intuitive Semantics for First-Degree Entailments and `Coupled Trees'*][Dunn1976]
* [S. C. Kleene, *Introduction to Metamathematics*, Section 64][Kleene1952]
* [G. Priest, *The Logic of Paradox*, Section III][Priest1979]
-/

@[expose] public section

universe u v w

namespace Cslib.Logic.Paraconsistent

/-- Propositional formulas of the many-valued logic evaluated in `TruthValue` over atom type `α`. -/
inductive Formula (α : Type u) : Type u where
  /-- A propositional atom. -/
  | atom : α → Formula α
  /-- Determinate truth constant (`⊤`). -/
  | top : Formula α
  /-- Paraconsistent negation (`¬`). -/
  | neg : Formula α → Formula α
  /-- General conjunction (meet in the height-2 truth order). -/
  | conj : Formula α → Formula α → Formula α
  /-- Determinate equality (`⇔`). -/
  | eqv : Formula α → Formula α → Formula α
  /-- General biconditional (`↔`). -/
  | iff : Formula α → Formula α → Formula α
  deriving DecidableEq, Repr

namespace Formula

variable {α : Type u} {ι : Type v} {κ : Type w}

/-! ### Derived connectives and atom support -/

/-- Determinate falsity constant `¬ ⊤`. -/
def bot : Formula α := neg top

/-- General disjunction `¬ (¬ p ∧ ¬ q)`. -/
def disj (p q : Formula α) : Formula α := neg (conj (neg p) (neg q))

/-- Determinate implication `p ⇔ (p ∧ q)`. -/
def imp (p q : Formula α) : Formula α := eqv p (conj p q)

/-- General implication `p ↔ (p ∧ q)`. -/
def gimp (p q : Formula α) : Formula α := iff p (conj p q)

/-- Determinate-truth modality `p ⇔ ⊤`. -/
def box (p : Formula α) : Formula α := eqv p top

/-- Determinate conjunction `box (p ∧ q)`. -/
def cconj (p q : Formula α) : Formula α := box (conj p q)

/-- Determinate disjunction `box (p ∨ q)`. -/
def cdisj (p q : Formula α) : Formula α := box (disj p q)

/-- Determinacy operator `cdisj (box p) (p ⇔ bot)`. -/
def detOp (p : Formula α) : Formula α := cdisj (box p) (eqv p bot)

/-- Indeterminacy operator `¬ (detOp p)`. -/
def indetOp (p : Formula α) : Formula α := neg (detOp p)

/-- Finite set of propositional atoms occurring in a formula. -/
def atoms [DecidableEq α] : Formula α → Finset α
  | atom x => {x}
  | top => ∅
  | neg p => p.atoms
  | conj p q => p.atoms ∪ q.atoms
  | eqv p q => p.atoms ∪ q.atoms
  | iff p q => p.atoms ∪ q.atoms

/-- Uniformly rename the propositional atoms of a formula along `f : α → β`. -/
def mapAtoms {β : Type*} (f : α → β) : Formula α → Formula β
  | atom x => atom (f x)
  | top => top
  | neg p => neg (p.mapAtoms f)
  | conj p q => conj (p.mapAtoms f) (q.mapAtoms f)
  | eqv p q => eqv (p.mapAtoms f) (q.mapAtoms f)
  | iff p q => iff (p.mapAtoms f) (q.mapAtoms f)

/-! ### Semantics and validity -/

/-- Evaluate a formula in `TruthValue ι` under valuation `v : α → TruthValue ι`. -/
def eval [DecidableEq ι] (v : α → TruthValue ι) : Formula α → TruthValue ι
  | atom x => v x
  | top => .det true
  | neg p => TruthValue.neg (p.eval v)
  | conj p q => TruthValue.conj (p.eval v) (q.eval v)
  | eqv p q => TruthValue.eqv (p.eval v) (q.eval v)
  | iff p q => TruthValue.iff (p.eval v) (q.eval v)

/-- A formula is valid over indeterminate domain `ι` if it evaluates to `TruthValue.det true` under
every valuation into `TruthValue ι`. -/
def Valid (ι : Type v) [DecidableEq ι] (φ : Formula α) : Prop :=
  ∀ v : α → TruthValue ι, φ.eval v = .det true

/-- A formula is valid in the restricted subdomain `TruthValue.domain U` if it evaluates to
`TruthValue.det true` under every valuation whose range lies in `TruthValue.domain U`. -/
def ValidIn [DecidableEq ι] (U : Set ι) (φ : Formula α) : Prop :=
  ∀ v : α → TruthValue ι, Set.range v ⊆ TruthValue.domain U → φ.eval v = .det true

section Semantics

variable [DecidableEq ι]

@[simp] theorem eval_atom (v : α → TruthValue ι) (x : α) : (atom x).eval v = v x := rfl
@[simp] theorem eval_top (v : α → TruthValue ι) : (top : Formula α).eval v = .det true := rfl
@[simp] theorem eval_bot (v : α → TruthValue ι) : (bot : Formula α).eval v = .det false := rfl

@[simp] theorem eval_disj (v : α → TruthValue ι) (p q : Formula α) :
    (disj p q).eval v = TruthValue.disj (p.eval v) (q.eval v) := rfl

theorem eval_box (v : α → TruthValue ι) (p : Formula α) :
    (box p).eval v = .det (decide (p.eval v = .det true)) := rfl

theorem eval_cconj (v : α → TruthValue ι) (p q : Formula α) :
    (cconj p q).eval v = .det (decide (p.eval v = .det true ∧ q.eval v = .det true)) := by
  simp only [cconj, eval_box, eval, TruthValue.conj_eq_true_iff]

theorem eval_cdisj_of_isDet (v : α → TruthValue ι) (p q : Formula α)
    (hp : (p.eval v).isDet = true) (hq : (q.eval v).isDet = true) :
    (cdisj p q).eval v = .det (decide (p.eval v = .det true ∨ q.eval v = .det true)) := by
  obtain ⟨bp, hbp⟩ := TruthValue.isDet_eq_true_iff.mp hp
  obtain ⟨bq, hbq⟩ := TruthValue.isDet_eq_true_iff.mp hq
  cases bp <;> cases bq <;> simp [cdisj, eval_box, hbp, hbq]

theorem eval_detOp (v : α → TruthValue ι) (p : Formula α) :
    (detOp p).eval v = .det (p.eval v).isDet := by
  rw [detOp, eval_cdisj_of_isDet v (box p) (eqv p bot) rfl rfl]
  cases hp : p.eval v with
  | det b => cases b <;> simp [box, eval, TruthValue.eqv, hp]
  | indet _ => simp [box, eval, TruthValue.eqv, hp]

theorem eval_indetOp (v : α → TruthValue ι) (p : Formula α) :
    (indetOp p).eval v = .det (p.eval v).isIndet := by
  simp [indetOp, eval, eval_detOp, TruthValue.isIndet]

theorem eval_imp_false_of (v : α → TruthValue ι) {p q : Formula α}
    (hp : p.eval v = .det true) (hq : q.eval v = .det false) :
    (imp p q).eval v = .det false := by
  simp [imp, eval, TruthValue.eqv, hp, hq]

theorem eval_imp_true_of_isDet (v : α → TruthValue ι) {p q : Formula α}
    (hp : (p.eval v).isDet = true) (hq : (q.eval v).isDet = true)
    (h : p.eval v = .det true → q.eval v = .det true) :
    (imp p q).eval v = .det true := by
  obtain ⟨bp, hbp⟩ := TruthValue.isDet_eq_true_iff.mp hp
  obtain ⟨bq, hbq⟩ := TruthValue.isDet_eq_true_iff.mp hq
  cases bp
  · cases bq <;> simp [imp, eval, TruthValue.eqv, hbp, hbq]
  · simp [imp, eval, TruthValue.eqv, hbp, h hbp]

/-- Coincidence: valuations agreeing on `φ.atoms` assign `φ` the same truth value. -/
theorem eval_congr [DecidableEq α] {v₁ v₂ : α → TruthValue ι} (φ : Formula α)
    (h : ∀ a ∈ φ.atoms, v₁ a = v₂ a) : φ.eval v₁ = φ.eval v₂ := by
  induction φ with
  | atom x => exact h x (by simp [atoms])
  | top => rfl
  | neg _ ih => simp only [eval, ih h]
  | conj _ _ ihp ihq | eqv _ _ ihp ihq | iff _ _ ihp ihq =>
    simp only [eval, ihp fun a ha => h a (Finset.mem_union_left _ ha),
      ihq fun a ha => h a (Finset.mem_union_right _ ha)]

/-- Evaluation preserves membership in a restricted subdomain `TruthValue.domain U`. -/
theorem eval_mem_domain (U : Set ι) {v : α → TruthValue ι}
    (hv : Set.range v ⊆ TruthValue.domain U) (φ : Formula α) :
    φ.eval v ∈ TruthValue.domain U := by
  induction φ with
  | atom x => exact hv ⟨x, rfl⟩
  | top => exact TruthValue.det_mem_domain U true
  | neg _ ih => exact TruthValue.neg_mem_domain ih
  | conj _ _ ihp ihq => exact TruthValue.conj_mem_domain ihp ihq
  | eqv _ _ _ _ => exact TruthValue.eqv_mem_domain _ _
  | iff _ _ ihp ihq => exact TruthValue.iff_mem_domain ihp ihq

/-- Injective maps between indeterminate index types commute with formula evaluation. -/
theorem eval_map_of_injective [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    (v : α → TruthValue ι) (φ : Formula α) :
    φ.eval (TruthValue.map f ∘ v) = TruthValue.map f (φ.eval v) := by
  induction φ with
  | atom _ | top => rfl
  | neg _ ih => simp only [eval, ih, TruthValue.map_neg]
  | conj _ _ ihp ihq => simp only [eval, ihp, ihq, TruthValue.map_conj_of_injective hf]
  | eqv _ _ ihp ihq => simp only [eval, ihp, ihq, TruthValue.map_eqv_of_injective hf]
  | iff _ _ ihp ihq => simp only [eval, ihp, ihq, TruthValue.map_iff_of_injective hf]

/-- Validity is contravariant along injections between indeterminate index types. -/
theorem Valid.of_injective [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    {φ : Formula α} (hv : Valid κ φ) : Valid ι φ := fun v => by
  have h := hv (TruthValue.map f ∘ v)
  rwa [eval_map_of_injective hf v φ, TruthValue.map_eq_det_iff] at h

/-- Equivalent indeterminate index types validate the exact same formulas. -/
theorem valid_iff_of_equiv [DecidableEq κ] (e : ι ≃ κ) (φ : Formula α) :
    Valid ι φ ↔ Valid κ φ :=
  ⟨Valid.of_injective e.symm.injective, Valid.of_injective e.injective⟩

/-- Restricted-domain validity on `U : Set ι` coincides with validity over the subtype `U`. -/
theorem validIn_iff_valid_subtype (U : Set ι) (φ : Formula α) :
    ValidIn U φ ↔ Valid U φ := by
  constructor
  · intro hv w
    have hrange : Set.range (TruthValue.map Subtype.val ∘ w) ⊆ TruthValue.domain U := by
      rintro _ ⟨a, rfl⟩
      exact (TruthValue.mem_domain_iff_exists_map U _).mpr ⟨w a, rfl⟩
    have h := hv (TruthValue.map Subtype.val ∘ w) hrange
    rwa [eval_map_of_injective Subtype.val_injective w φ, TruthValue.map_eq_det_iff] at h
  · intro hv v hrange
    let w : α → TruthValue U := fun a =>
      match h : v a with
      | .det b => .det b
      | .indet x => .indet ⟨x, (TruthValue.indet_mem_domain_iff U x).mp (h ▸ hrange ⟨a, rfl⟩)⟩
    have hcomp : TruthValue.map Subtype.val ∘ w = v := funext fun a => by
      dsimp only [Function.comp_apply, w]
      split <;> next h => exact h.symm
    rw [← hcomp, eval_map_of_injective Subtype.val_injective w φ, hv w]
    rfl

/-- Validity over `ι` implies validity in every restricted subdomain `U : Set ι`. -/
theorem Valid.validIn (U : Set ι) {φ : Formula α} (hv : Valid ι φ) : ValidIn U φ :=
  (validIn_iff_valid_subtype U φ).mpr (hv.of_injective Subtype.val_injective)

end Semantics

/-! ### Implication explosion and paracompleteness under single-designated validity -/

theorem valid_top [DecidableEq ι] : Valid ι (top : Formula α) := fun _ => rfl

theorem not_valid_atom [DecidableEq ι] (a : α) : ¬ Valid ι (atom a) := fun hv => by
  cases hv fun _ => .det false

/-- When `ι` is empty, the logic collapses to classical propositional logic and validates explosion
for determinate implication. -/
theorem valid_empty_imp_explosion [DecidableEq ι] [IsEmpty ι] (a b : α) :
    Valid ι (imp (conj (atom a) (neg (atom a))) (atom b)) := fun v => by
  cases ha : v a with
  | indet x => exact isEmptyElim x
  | det ba =>
    cases hb : v b with
    | indet y => exact isEmptyElim y
    | det bb => cases ba <;> cases bb <;> simp [imp, eval, TruthValue.eqv, ha, hb]

/-- When `ι` is empty, the logic validates explosion for general implication. -/
theorem valid_empty_gimp_explosion [DecidableEq ι] [IsEmpty ι] (a b : α) :
    Valid ι (gimp (conj (atom a) (neg (atom a))) (atom b)) := fun v => by
  cases ha : v a with
  | indet x => exact isEmptyElim x
  | det ba =>
    cases hb : v b with
    | indet y => exact isEmptyElim y
    | det bb => cases ba <;> cases bb <;> simp [gimp, eval, ha, hb]

/-- Whenever `ι` is nonempty, the object-language explosion formula `(a ∧ ¬ a) ⇒ b` for determinate
implication fails single-designated validity `Valid ι` for distinct atoms `a ≠ b`. Because `imp`
lacks a Deduction Theorem under `designated = {.det true}`, this does not yield consequence-level
paraconsistency (see `LogicalMatrix.truthValue_entails_explosion` and
`LogicalMatrix.paraconsistentTruthValue`). -/
theorem not_valid_imp_explosion_of_nonempty [DecidableEq ι] [Nonempty ι]
    {a b : α} (hab : a ≠ b) :
    ¬ Valid ι (imp (conj (atom a) (neg (atom a))) (atom b)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  intro hv
  have h := hv fun c => if c = a then .indet x₀ else .det false
  simp [imp, eval, TruthValue.eqv, hab.symm] at h

/-- Whenever `ι` is nonempty, the object-language explosion formula `(a ∧ ¬ a) → b` for general
implication fails single-designated validity `Valid ι` for distinct atoms `a ≠ b`. As with `imp`,
this reflects the failure of the Deduction Theorem under `designated = {.det true}` rather than
consequence-level paraconsistency. -/
theorem not_valid_gimp_explosion_of_nonempty [DecidableEq ι] [Nonempty ι]
    {a b : α} (hab : a ≠ b) :
    ¬ Valid ι (gimp (conj (atom a) (neg (atom a))) (atom b)) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  intro hv
  have h := hv fun c => if c = a then .indet x₀ else .det false
  simp [gimp, eval, TruthValue.iff, hab.symm] at h

/-- Whenever `ι` is nonempty, single-designated validity `Valid ι` is paracomplete: the Law of
Excluded Middle `a ∨ ¬ a` is not valid. -/
theorem not_valid_em_of_nonempty [DecidableEq ι] [Nonempty ι] (a : α) :
    ¬ Valid ι (disj (atom a) (neg (atom a))) := by
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  intro hv
  have h := hv fun _ => .indet x₀
  simp [eval] at h

/-! ### Finite-domain reduction and decidability -/

private noncomputable def finEmbOfCardLe [Fintype κ] {n : ℕ} (h : n ≤ Fintype.card κ) :
    Fin n ↪ κ :=
  (Fin.castLEEmb h).trans (Fintype.equivFin κ).symm.toEmbedding

private noncomputable def finEmbOfInfinite [Infinite κ] (n : ℕ) : Fin n ↪ κ :=
  Fin.valEmbedding.trans (Infinite.natEmbedding κ)

/-- Finite-domain reduction: if `κ` admits an embedding of `Fin φ.atoms.card`, then validity of `φ`
over `κ` implies validity of `φ` over every indeterminate domain `ι`. -/
theorem valid_of_embedding_atoms [DecidableEq α] [DecidableEq ι] [DecidableEq κ]
    (φ : Formula α) (e : Fin φ.atoms.card ↪ κ) (hv : Valid κ φ) : Valid ι φ := by
  intro v
  let usedAtom : α → Finset ι := fun a =>
    match v a with
    | .det _ => ∅
    | .indet x => {x}
  let used : Finset ι := φ.atoms.biUnion usedAtom
  have hcard : used.card ≤ φ.atoms.card :=
    calc used.card ≤ ∑ a ∈ φ.atoms, (usedAtom a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ φ.atoms, 1 := Finset.sum_le_sum fun _ _ => by dsimp only [usedAtom]; split <;> simp
      _ = φ.atoms.card := by simp
  let h : used ↪ κ := used.equivFin.toEmbedding.trans ((Fin.castLEEmb hcard).trans e)
  let vUsed : α → TruthValue used := fun a =>
    if ha : a ∈ φ.atoms then
      match hval : v a with
      | .det b => .det b
      | .indet x => .indet ⟨x, Finset.mem_biUnion.mpr ⟨a, ha, by simp [usedAtom, hval]⟩⟩
    else .det true
  have hagree : φ.eval (TruthValue.map Subtype.val ∘ vUsed) = φ.eval v :=
    eval_congr φ fun a ha => by
      simp only [Function.comp_apply, vUsed, ha, ↓reduceDIte]
      split <;> next hb => exact hb.symm
  have heval_k := hv (TruthValue.map h ∘ vUsed)
  rw [eval_map_of_injective h.injective vUsed φ, TruthValue.map_eq_det_iff] at heval_k
  rw [← hagree, eval_map_of_injective Subtype.val_injective vUsed φ, heval_k]
  rfl

/-- If `κ` is finite with `φ.atoms.card ≤ Fintype.card κ` and embeds into `ι`, then validity of `φ`
over `ι` is equivalent to validity of `φ` over `κ`. -/
theorem valid_iff_of_card_le [DecidableEq α] [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (φ : Formula α) (hcard : φ.atoms.card ≤ Fintype.card κ) (e : κ ↪ ι) :
    Valid ι φ ↔ Valid κ φ :=
  ⟨Valid.of_injective e.injective, valid_of_embedding_atoms φ (finEmbOfCardLe hcard)⟩

/-- Finite-domain reduction for `ℕ`: a formula with at most `n` atoms is valid in the countably
infinite-valued logic iff it is valid in the `(n + 2)`-valued logic over `Fin n`. -/
theorem valid_nat_iff_fin [DecidableEq α] (φ : Formula α) {n : ℕ} (hn : φ.atoms.card ≤ n) :
    Valid ℕ φ ↔ Valid (Fin n) φ :=
  valid_iff_of_card_le φ (by simpa using hn) Fin.valEmbedding

/-- All infinite indeterminate domains validate the exact same set of formulas. -/
theorem valid_iff_of_infinite [DecidableEq ι] [DecidableEq κ] [Infinite ι] [Infinite κ]
    (φ : Formula α) : Valid ι φ ↔ Valid κ φ := by
  classical
  exact ⟨valid_of_embedding_atoms φ (finEmbOfInfinite _),
    valid_of_embedding_atoms φ (finEmbOfInfinite _)⟩

/-- Validity over an infinite domain `ι` coincides with `ValidIn U` whenever `U : Set ι` is
infinite or finite of cardinality at least `φ.atoms.card`. -/
theorem valid_iff_validIn [DecidableEq α] [DecidableEq ι] [Infinite ι]
    (U : Set ι) (φ : Formula α)
    (hU : U.Infinite ∨ ∃ hfin : U.Finite, φ.atoms.card ≤ hfin.toFinset.card) :
    Valid ι φ ↔ ValidIn U φ := by
  rw [validIn_iff_valid_subtype]
  rcases hU with hinf | ⟨hfin, hcard⟩
  · have : Infinite U := hinf.to_subtype
    exact valid_iff_of_infinite φ
  · let _ : Fintype U := hfin.fintype
    rw [Set.Finite.card_toFinset] at hcard
    exact valid_iff_of_card_le φ hcard (Function.Embedding.subtype _)

/-- Validity of `φ` reduces to valuations defined on the finite atom support `φ.atoms`. -/
theorem valid_iff_forall_atoms [DecidableEq α] [DecidableEq ι] (φ : Formula α) :
    Valid ι φ ↔
      ∀ v : φ.atoms → TruthValue ι,
        φ.eval (fun a => if h : a ∈ φ.atoms then v ⟨a, h⟩ else .det true) = .det true :=
  ⟨fun hv _ => hv _, fun hv v => by
    rw [eval_congr φ (v₂ := fun a => if _ : a ∈ φ.atoms then v a else .det true)
      fun a ha => by simp [ha]]
    exact hv fun x => v x.val⟩

/-- Validity over any finite indeterminate domain is decidable. -/
instance decidableValidOfFintype [DecidableEq α] [DecidableEq ι] [Fintype ι]
    (φ : Formula α) : Decidable (Valid ι φ) :=
  decidable_of_iff' _ (valid_iff_forall_atoms φ)

/-- Constructive decidability of countably infinite-valued validity `Valid ℕ φ` via reduction to
`Fin φ.atoms.card`. -/
instance decidableValidNat [DecidableEq α] (φ : Formula α) : Decidable (Valid ℕ φ) :=
  decidable_of_iff (Valid (Fin φ.atoms.card) φ) (valid_nat_iff_fin φ le_rfl).symm

/-- Decidability of validity over any infinite indeterminate domain `ι`. -/
noncomputable def decidableValidOfInfinite [DecidableEq α] [DecidableEq ι] [Infinite ι]
    (φ : Formula α) : Decidable (Valid ι φ) :=
  decidable_of_iff (Valid ℕ φ) (valid_iff_of_infinite φ).symm

/-! ### Dugundji-style pigeonhole separation and strict hierarchy -/

/-- Determinate conjunction over a list of formulas. -/
def listCConj : List (Formula α) → Formula α
  | [] => top
  | p :: ps => cconj p (listCConj ps)

/-- Determinate disjunction over a list of formulas. -/
def listCDisj : List (Formula α) → Formula α
  | [] => bot
  | p :: ps => cdisj p (listCDisj ps)

/-- Formula asserting that every formula in `ps` evaluates to an indeterminate truth value. -/
def listIndet (ps : List (Formula α)) : Formula α :=
  listCConj (ps.map indetOp)

/-- Formula asserting that two syntactically distinct formulas in `ps` evaluate to the same value.
-/
def existsDistinctEqv [DecidableEq α] (ps : List (Formula α)) : Formula α :=
  listCDisj (((ps ×ˢ ps).filter fun xy => xy.1 ≠ xy.2).map fun xy => eqv xy.1 xy.2)

/-- Dugundji-style pigeonhole separation formula on `vars` [Dugundji1940]: if every atom in `vars`
is indeterminate, then some two distinct atoms in `vars` take the same truth value. -/
def pigeonholeFormula [DecidableEq α] (vars : List α) : Formula α :=
  imp (listIndet (vars.map atom)) (existsDistinctEqv (vars.map atom))

/-- Standard `n`-atom pigeonhole separation formula over `ℕ`. -/
def natPigeonholeFormula (n : ℕ) : Formula ℕ :=
  pigeonholeFormula (List.range n)

section Pigeonhole

variable [DecidableEq ι]

theorem eval_listCConj (v : α → TruthValue ι) (ps : List (Formula α)) :
    (listCConj ps).eval v = .det (decide (∀ p ∈ ps, p.eval v = .det true)) := by
  induction ps with
  | nil => simp [listCConj]
  | cons _ _ ih => simp [listCConj, eval_cconj, ih]

theorem eval_listCDisj (v : α → TruthValue ι) (ps : List (Formula α))
    (hdet : ∀ p ∈ ps, (p.eval v).isDet = true) :
    (listCDisj ps).eval v = .det (decide (∃ p ∈ ps, p.eval v = .det true)) := by
  induction ps with
  | nil => simp [listCDisj]
  | cons p ps ih =>
    have ih' := ih fun q hq => hdet q (List.mem_cons_of_mem _ hq)
    have htail : ((listCDisj ps).eval v).isDet = true := by rw [ih']; rfl
    simp [listCDisj, eval_cdisj_of_isDet v p (listCDisj ps) (hdet p List.mem_cons_self) htail, ih']

theorem eval_listIndet (v : α → TruthValue ι) (ps : List (Formula α)) :
    (listIndet ps).eval v = .det (decide (∀ p ∈ ps, (p.eval v).isIndet = true)) := by
  simp only [listIndet, eval_listCConj, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_indetOp, TruthValue.det.injEq]

theorem eval_existsDistinctEqv [DecidableEq α] (v : α → TruthValue ι) (ps : List (Formula α)) :
    (existsDistinctEqv ps).eval v =
      .det (decide (∃ p₁ ∈ ps, ∃ p₂ ∈ ps, p₁ ≠ p₂ ∧ p₁.eval v = p₂.eval v)) := by
  unfold existsDistinctEqv
  rw [eval_listCDisj]
  · congr 1
    rw [decide_eq_decide]
    simp only [List.mem_map, List.mem_filter, List.mem_product, Prod.exists, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨p₁, p₂, ⟨⟨hp₁, hp₂⟩, hne⟩, rfl⟩, heq⟩
      exact ⟨p₁, hp₁, p₂, hp₂, hne, TruthValue.eqv_eq_true_iff.mp heq⟩
    · rintro ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩
      exact ⟨eqv p₁ p₂, ⟨p₁, p₂, ⟨⟨hp₁, hp₂⟩, hne⟩, rfl⟩, by simp [eval, heq]⟩
  · intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact TruthValue.isDet_eqv _ _

/-- If `vars` is duplicate-free and `Fintype.card ι < vars.length`, then `pigeonholeFormula vars`
is valid over `ι`. -/
theorem valid_pigeonholeFormula_of_card_lt [DecidableEq α] [Fintype ι]
    {vars : List α} (hnd : vars.Nodup) (hcard : Fintype.card ι < vars.length) :
    Valid ι (pigeonholeFormula vars) := by
  intro v
  have hdet1 : ((listIndet (vars.map atom)).eval v).isDet = true := by rw [eval_listIndet]; rfl
  have hdet2 : ((existsDistinctEqv (vars.map atom)).eval v).isDet = true := by
    rw [eval_existsDistinctEqv]; rfl
  refine eval_imp_true_of_isDet v hdet1 hdet2 fun h => ?_
  rw [eval_listIndet, TruthValue.det.injEq, decide_eq_true_eq] at h
  have hindet : ∀ k : Fin vars.length, ∃ x : ι, v (vars.get k) = .indet x := fun k =>
    TruthValue.isIndet_eq_true_iff.mp
      (h (atom (vars.get k)) (List.mem_map_of_mem (List.get_mem vars k)))
  choose g hg using hindet
  obtain ⟨k₁, k₂, hne, hgeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hcard)
  rw [eval_existsDistinctEqv, TruthValue.det.injEq, decide_eq_true_eq]
  refine ⟨atom (vars.get k₁), List.mem_map_of_mem (List.get_mem vars k₁),
    atom (vars.get k₂), List.mem_map_of_mem (List.get_mem vars k₂),
    fun heq => hne (hnd.get_inj_iff.mp (atom.inj heq)), ?_⟩
  change v (vars.get k₁) = v (vars.get k₂)
  rw [hg k₁, hg k₂, hgeq]

/-- If `ι` admits an embedding of `Fin vars.length`, then `pigeonholeFormula vars` is not valid
over `ι`. -/
theorem not_valid_pigeonholeFormula_of_embedding [DecidableEq α]
    {vars : List α} (e : Fin vars.length ↪ ι) :
    ¬ Valid ι (pigeonholeFormula vars) := by
  intro hv
  let v : α → TruthValue ι := fun a =>
    if h : a ∈ vars then .indet (e ⟨vars.idxOf a, List.idxOf_lt_length_iff.mpr h⟩) else .det true
  have heval : (pigeonholeFormula vars).eval v = .det false := by
    refine eval_imp_false_of v ?_ ?_
    · rw [eval_listIndet, TruthValue.det.injEq, decide_eq_true_eq]
      intro p hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      simp [v, ha]
    · rw [eval_existsDistinctEqv, TruthValue.det.injEq, decide_eq_false_iff_not]
      rintro ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩
      obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.mp hp₂
      simp only [eval_atom, v, ha₁, ha₂, ↓reduceDIte, TruthValue.indet.injEq] at heq
      have hidx : vars.idxOf a₁ = vars.idxOf a₂ := congrArg Fin.val (e.injective heq)
      have ha_eq : a₁ = a₂ := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha₁)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha₂)
        rw [← h1, ← h2]
        congr 1
      exact hne (congrArg atom ha_eq)
  cases (hv v).symm.trans heval

/-- Exact cardinality threshold: for finite `ι` and duplicate-free `vars`, `pigeonholeFormula vars`
is valid over `ι` iff `Fintype.card ι < vars.length`. -/
theorem valid_pigeonholeFormula_iff_card_lt [DecidableEq α] [Fintype ι]
    {vars : List α} (hnd : vars.Nodup) :
    Valid ι (pigeonholeFormula vars) ↔ Fintype.card ι < vars.length :=
  ⟨fun hv =>
    lt_of_not_ge fun hle => not_valid_pigeonholeFormula_of_embedding (finEmbOfCardLe hle) hv,
   valid_pigeonholeFormula_of_card_lt hnd⟩

/-- Over any infinite indeterminate domain, `pigeonholeFormula vars` is invalid. -/
theorem not_valid_pigeonholeFormula_of_infinite [DecidableEq α] [Infinite ι] (vars : List α) :
    ¬ Valid ι (pigeonholeFormula vars) :=
  not_valid_pigeonholeFormula_of_embedding (finEmbOfInfinite vars.length)

/-- Exact cardinality threshold for `natPigeonholeFormula n` over finite `ι`. -/
theorem valid_natPigeonholeFormula_iff [Fintype ι] (n : ℕ) :
    Valid ι (natPigeonholeFormula n) ↔ Fintype.card ι < n := by
  simpa [natPigeonholeFormula] using
    valid_pigeonholeFormula_iff_card_lt (ι := ι) (List.nodup_range (n := n))

/-- `natPigeonholeFormula n` is invalid over every infinite indeterminate domain. -/
theorem not_valid_natPigeonholeFormula_of_infinite [Infinite ι] (n : ℕ) :
    ¬ Valid ι (natPigeonholeFormula n) :=
  not_valid_pigeonholeFormula_of_infinite (ι := ι) (List.range n)

/-- Two finite indeterminate cardinalities validate the same formulas iff they are equal. -/
theorem valid_fin_eq_iff (m n : ℕ) :
    (∀ φ : Formula ℕ, Valid (Fin m) φ ↔ Valid (Fin n) φ) ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ fun _ => Iff.rfl⟩
  have h1 := (h (natPigeonholeFormula (n + 1))).mpr
    ((valid_natPigeonholeFormula_iff (ι := Fin n) (n + 1)).mpr (by simp))
  have h2 := (h (natPigeonholeFormula (m + 1))).mp
    ((valid_natPigeonholeFormula_iff (ι := Fin m) (m + 1)).mpr (by simp))
  rw [valid_natPigeonholeFormula_iff, Fintype.card_fin] at h1 h2
  omega

/-- Strict descending hierarchy of finite-valued logics: for `m < n`, every formula valid over
`Fin n` is valid over `Fin m`, while `natPigeonholeFormula n` is valid over `Fin m` but not over
`Fin n`. -/
theorem valid_fin_strict_hierarchy {m n : ℕ} (hmn : m < n) :
    (∀ φ : Formula ℕ, Valid (Fin n) φ → Valid (Fin m) φ) ∧
      ∃ φ : Formula ℕ, Valid (Fin m) φ ∧ ¬ Valid (Fin n) φ :=
  ⟨fun _ hv => hv.of_injective (Fin.castLE_injective hmn.le),
   natPigeonholeFormula n,
   (valid_natPigeonholeFormula_iff (ι := Fin m) n).mpr (by simpa using hmn),
   by simp [valid_natPigeonholeFormula_iff]⟩

end Pigeonhole

end Formula

/-! ### General logical matrices and Dugundji's theorem -/

/-- A logical matrix over carrier `M` for `Formula`: a set of designated truth values together
with arbitrary interpretations of the five primitive connectives `top`, `neg`, `conj`, `eqv`,
and `iff`. -/
structure LogicalMatrix (M : Type w) where
  /-- Designated truth values of the matrix. -/
  designated : Set M
  /-- Interpretation of determinate truth `⊤`. -/
  top : M
  /-- Interpretation of paraconsistent negation `¬`. -/
  neg : M → M
  /-- Interpretation of general conjunction `∧`. -/
  conj : M → M → M
  /-- Interpretation of determinate equality `⇔`. -/
  eqv : M → M → M
  /-- Interpretation of general biconditional `↔`. -/
  iff : M → M → M

namespace LogicalMatrix

variable {α : Type u} {ι : Type v} {M : Type w}

/-- Evaluate a formula in a logical matrix `ℳ` under valuation `v : α → M`. -/
def eval (ℳ : LogicalMatrix M) (v : α → M) : Formula α → M
  | .atom x => v x
  | .top => ℳ.top
  | .neg p => ℳ.neg (ℳ.eval v p)
  | .conj p q => ℳ.conj (ℳ.eval v p) (ℳ.eval v q)
  | .eqv p q => ℳ.eqv (ℳ.eval v p) (ℳ.eval v q)
  | .iff p q => ℳ.iff (ℳ.eval v p) (ℳ.eval v q)

/-- A formula is valid in a logical matrix `ℳ` if it evaluates to a designated value under
every valuation into `M`. -/
def Valid (ℳ : LogicalMatrix M) (φ : Formula α) : Prop :=
  ∀ v : α → M, ℳ.eval v φ ∈ ℳ.designated

/-- Semantic consequence (entailment) in a logical matrix `ℳ`: `Γ` entails `φ` if every valuation
sending every premise in `Γ` to a designated value also sends `φ` to a designated value. -/
def Entails (ℳ : LogicalMatrix M) (Γ : Set (Formula α)) (φ : Formula α) : Prop :=
  ∀ v : α → M, (∀ γ ∈ Γ, ℳ.eval v γ ∈ ℳ.designated) → ℳ.eval v φ ∈ ℳ.designated

/-- The single-designated many-valued logical matrix on `TruthValue ι`, with designated set
`{.det true}` and the built-in `TruthValue` connective operations. At `ι = Unit`, this agrees on
the `{neg, conj, disj}` fragment with Kleene's strong three-valued matrix `K₃`
[Kleene1952, Section 64], extending it with `top`, classical two-valued equality `eqv` (which
defines truth-determinacy `box`/`detOp`, determinate falsity `eqv p bot`, and classical/exclusion
negation `neg (box p)`, equivalently `eqv (box p) bot`, none expressible in `K₃`), and `iff`. At
the consequence level (`Entails`), this matrix is explosive for every `ι` and paracomplete for
every nonempty `ι`; see `paraconsistentTruthValue` for the genuinely paraconsistent matrix whose
`{neg, conj, disj}` fragment at `ι = Unit` agrees with Priest's `LP` [Priest1979, Section III]. -/
def truthValue (ι : Type v) [DecidableEq ι] : LogicalMatrix (TruthValue ι) where
  designated := {.det true}
  top := .det true
  neg := TruthValue.neg
  conj := TruthValue.conj
  eqv := TruthValue.eqv
  iff := TruthValue.iff

/-- The paraconsistent logical matrix on `TruthValue ι`, with designated set
`{v : TruthValue ι | v ≠ .det false}` (every non-false value: `.det true` and all indeterminate
values `.indet x`) and the built-in `TruthValue` connective operations. At `ι = Unit`, this agrees
on the `{neg, conj, disj}` fragment with Priest's three-valued Logic of Paradox `LP`
[Priest1979, Section III], extending it with `top`, classical two-valued equality `eqv` (which
defines classical negation `eqv p bot` and truth-determinacy `box`/`detOp`, neither expressible in
`LP`), and `iff`. For every nonempty `ι`, indeterminate values behave as truth-value gluts, making
`Entails` non-explosive while validating the Law of Excluded Middle. -/
def paraconsistentTruthValue (ι : Type v) [DecidableEq ι] : LogicalMatrix (TruthValue ι) :=
  { truthValue ι with designated := {v : TruthValue ι | v ≠ .det false} }

private theorem eval_congr_ops {ℳ₁ ℳ₂ : LogicalMatrix M}
    (htop : ℳ₁.top = ℳ₂.top) (hneg : ℳ₁.neg = ℳ₂.neg) (hconj : ℳ₁.conj = ℳ₂.conj)
    (heqv : ℳ₁.eqv = ℳ₂.eqv) (hiff : ℳ₁.iff = ℳ₂.iff)
    (v : α → M) (φ : Formula α) : ℳ₁.eval v φ = ℳ₂.eval v φ := by
  induction φ with
  | atom _ => rfl
  | top => exact htop
  | neg _ ih => simp only [eval, hneg, ih]
  | conj _ _ ihp ihq => simp only [eval, hconj, ihp, ihq]
  | eqv _ _ ihp ihq => simp only [eval, heqv, ihp, ihq]
  | iff _ _ ihp ihq => simp only [eval, hiff, ihp, ihq]

/-- Evaluation in `LogicalMatrix.truthValue ι` agrees with `Formula.eval`. -/
theorem eval_truthValue [DecidableEq ι] (v : α → TruthValue ι) (φ : Formula α) :
    (truthValue ι).eval v φ = φ.eval v := by
  induction φ with
  | atom _ | top => rfl
  | neg _ ih => exact congrArg TruthValue.neg ih
  | conj _ _ ihp ihq => exact congrArg₂ TruthValue.conj ihp ihq
  | eqv _ _ ihp ihq => exact congrArg₂ TruthValue.eqv ihp ihq
  | iff _ _ ihp ihq => exact congrArg₂ TruthValue.iff ihp ihq

/-- Evaluation in `LogicalMatrix.paraconsistentTruthValue ι` agrees with `Formula.eval`. -/
theorem eval_paraconsistentTruthValue [DecidableEq ι] (v : α → TruthValue ι) (φ : Formula α) :
    (paraconsistentTruthValue ι).eval v φ = φ.eval v :=
  (eval_congr_ops (ℳ₁ := paraconsistentTruthValue ι) (ℳ₂ := truthValue ι)
    rfl rfl rfl rfl rfl v φ).trans (eval_truthValue v φ)

/-- Validity in `LogicalMatrix.truthValue ι` coincides with `Formula.Valid ι`. -/
theorem valid_truthValue [DecidableEq ι] (φ : Formula α) :
    (truthValue ι).Valid φ ↔ Formula.Valid ι φ := by
  simp only [Valid, eval_truthValue]
  exact forall_congr' fun _ => Set.mem_singleton_iff

/-- For every `ι`, the single-designated matrix `truthValue ι` is explosive at the consequence
level: contradictory premises `{p, ¬p}` vacuously entail every formula `q`. -/
theorem truthValue_entails_explosion [DecidableEq ι] (p q : Formula α) :
    (truthValue ι).Entails {p, Formula.neg p} q := by
  intro v hv
  have hp : p.eval v = .det true := by
    have h := hv p (Set.mem_insert_self p _)
    rwa [eval_truthValue] at h
  have hnp : (Formula.neg p).eval v = .det true := by
    have h := hv (Formula.neg p) (Set.mem_insert_of_mem p rfl)
    rwa [eval_truthValue] at h
  rw [Formula.eval, hp] at hnp
  cases hnp

/-- For every `ι`, the single-designated matrix `truthValue ι` is explosive from a conjoined
contradiction `{p ∧ ¬p}`. -/
theorem truthValue_entails_conj_explosion [DecidableEq ι] (p q : Formula α) :
    (truthValue ι).Entails {Formula.conj p (Formula.neg p)} q := by
  intro v hv
  have h : (Formula.conj p (Formula.neg p)).eval v = .det true := by
    have h' := hv (Formula.conj p (Formula.neg p)) rfl
    rwa [eval_truthValue] at h'
  rw [Formula.eval, TruthValue.conj_eq_true_iff, Formula.eval] at h
  have hnp := h.2
  rw [h.1] at hnp
  cases hnp

/-- Whenever `ι` is nonempty, `paraconsistentTruthValue ι` is genuinely paraconsistent at the
consequence level: for distinct atoms `a ≠ b`, `{a, ¬a}` does not entail `b`
[Priest1979, Section III]. -/
theorem not_paraconsistentTruthValue_entails_explosion_of_nonempty [DecidableEq ι] [Nonempty ι]
    {a b : α} (hab : a ≠ b) :
    ¬ (paraconsistentTruthValue ι).Entails {Formula.atom a, Formula.neg (Formula.atom a)}
      (Formula.atom b) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  intro hent
  have h := hent (fun c => if c = a then .indet x₀ else .det false) fun γ hγ => by
    rcases hγ with rfl | rfl <;>
      rw [eval_paraconsistentTruthValue] <;>
      simp [paraconsistentTruthValue, Formula.eval]
  rw [eval_paraconsistentTruthValue] at h
  simp [paraconsistentTruthValue, hab.symm] at h

/-- Whenever `ι` is nonempty, `paraconsistentTruthValue ι` is non-explosive from a conjoined
contradiction: for distinct atoms `a ≠ b`, `{a ∧ ¬a}` does not entail `b`. -/
theorem not_paraconsistentTruthValue_entails_conj_explosion_of_nonempty [DecidableEq ι]
    [Nonempty ι] {a b : α} (hab : a ≠ b) :
    ¬ (paraconsistentTruthValue ι).Entails
      {Formula.conj (Formula.atom a) (Formula.neg (Formula.atom a))} (Formula.atom b) := by
  intro hent
  refine not_paraconsistentTruthValue_entails_explosion_of_nonempty (ι := ι) hab fun v hv =>
    hent v fun γ hγ => ?_
  rw [Set.mem_singleton_iff.mp hγ, eval_paraconsistentTruthValue, Formula.eval, Formula.eval]
  have ha := hv (Formula.atom a) (Set.mem_insert_self _ _)
  have hna := hv (Formula.neg (Formula.atom a)) (Set.mem_insert_of_mem _ rfl)
  rw [eval_paraconsistentTruthValue] at ha hna
  cases h : v a with
  | det d => cases d <;> simp [paraconsistentTruthValue, Formula.eval, h] at ha hna
  | indet x => simp [paraconsistentTruthValue, Formula.eval, h]

/-- For every `ι`, the paraconsistent matrix `paraconsistentTruthValue ι` validates the Law of
Excluded Middle `p ∨ ¬p` (matching Priest's `LP` on `{neg, conj, disj}`
[Priest1979, Section III]). -/
theorem paraconsistentTruthValue_valid_em [DecidableEq ι] (p : Formula α) :
    (paraconsistentTruthValue ι).Valid (Formula.disj p (Formula.neg p)) := by
  intro v h
  rw [eval_paraconsistentTruthValue, Formula.eval_disj, TruthValue.disj_eq_false_iff,
    Formula.eval] at h
  have hnp := h.2
  rw [h.1] at hnp
  cases hnp

/-- Matrix evaluation commutes with uniform atom renaming. -/
theorem eval_mapAtoms {β : Type*} (ℳ : LogicalMatrix M) (f : α → β) (v : β → M)
    (φ : Formula α) : ℳ.eval v (φ.mapAtoms f) = ℳ.eval (v ∘ f) φ := by
  induction φ with
  | atom _ | top => rfl
  | neg _ ih => simp only [Formula.mapAtoms, eval, ih]
  | conj _ _ ihp ihq | eqv _ _ ihp ihq | iff _ _ ihp ihq =>
    simp only [Formula.mapAtoms, eval, ihp, ihq]

end LogicalMatrix

namespace Formula

variable {α : Type u} {ι : Type v} {κ : Type w}

/-- Formula evaluation in `TruthValue ι` commutes with uniform atom renaming. -/
theorem eval_mapAtoms [DecidableEq ι] {β : Type*} (f : α → β) (v : β → TruthValue ι)
    (φ : Formula α) : (φ.mapAtoms f).eval v = φ.eval (v ∘ f) := by
  rw [← LogicalMatrix.eval_truthValue, ← LogicalMatrix.eval_truthValue]
  exact (LogicalMatrix.truthValue ι).eval_mapAtoms f v φ

private theorem valid_mapAtoms_existsDistinctEqv [DecidableEq α] [DecidableEq ι]
    {vars : List α} {σ : α → α}
    (hcoll : ∃ a₁ ∈ vars, ∃ a₂ ∈ vars, a₁ ≠ a₂ ∧ σ a₁ = σ a₂) :
    Valid ι ((existsDistinctEqv (vars.map atom)).mapAtoms σ) := by
  intro v
  obtain ⟨a₁, ha₁, a₂, ha₂, hne, heq⟩ := hcoll
  rw [eval_mapAtoms, eval_existsDistinctEqv, TruthValue.det.injEq, decide_eq_true_eq]
  exact ⟨atom a₁, List.mem_map_of_mem ha₁, atom a₂, List.mem_map_of_mem ha₂,
    fun h => hne (atom.inj h), congrArg v heq⟩

end Formula

/-- Dugundji's pigeonhole forcing lemma [Dugundji1940]: any finite logical matrix validating every
formula valid over `ι` must validate `Formula.existsDistinctEqv (vars.map Formula.atom)` whenever
`vars` is duplicate-free with `Fintype.card M < vars.length`. -/
theorem LogicalMatrix.valid_existsDistinctEqv {α : Type u} {ι : Type v} {M : Type w}
    [DecidableEq α] [DecidableEq ι] [Fintype M] (ℳ : LogicalMatrix M)
    (hsound : ∀ ψ : Formula α, Formula.Valid ι ψ → ℳ.Valid ψ)
    {vars : List α} (hnd : vars.Nodup) (hcard : Fintype.card M < vars.length) :
    ℳ.Valid (Formula.existsDistinctEqv (vars.map Formula.atom)) := by
  intro v
  obtain ⟨k₁, k₂, hne, hveq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin vars.length => v (vars.get k))
      (by simpa using hcard)
  let σ : α → α := fun a => if a = vars.get k₂ then vars.get k₁ else a
  have hcomp : v ∘ σ = v := funext fun a => by
    dsimp only [Function.comp_apply, σ]
    split_ifs with ha
    · rw [ha, hveq]
    · rfl
  have hvalid :
      Formula.Valid ι ((Formula.existsDistinctEqv (vars.map Formula.atom)).mapAtoms σ) :=
    Formula.valid_mapAtoms_existsDistinctEqv
      ⟨vars.get k₁, List.get_mem vars k₁, vars.get k₂, List.get_mem vars k₂,
        fun h => hne (hnd.get_inj_iff.mp h), by simp [σ]⟩
  have hm := hsound _ hvalid v
  rwa [ℳ.eval_mapAtoms σ v, hcomp] at hm

namespace Formula

variable {α : Type u} {ι : Type v} {κ : Type w}

/-- Dugundji's theorem [Dugundji1940]: over any infinite atom type `α`, no finite logical matrix
is characteristic for the infinite-valued logic `Valid ι`. -/
theorem valid_ne_logicalMatrix_valid [DecidableEq ι] [Infinite α] [Infinite ι]
    {M : Type w} [Finite M] (ℳ : LogicalMatrix M) :
    (Valid ι : Formula α → Prop) ≠ ℳ.Valid := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  intro h
  let e : ℕ ↪ α := Infinite.natEmbedding α
  let vars : List α := (List.range (Fintype.card M + 1)).map e
  have hnd : vars.Nodup := (List.nodup_range).map e.injective
  have hlen : Fintype.card M < vars.length := by
    simp [vars]
  have hm : ℳ.Valid (existsDistinctEqv (vars.map atom)) :=
    ℳ.valid_existsDistinctEqv (ι := ι) (fun ψ hψ => h ▸ hψ) hnd hlen
  have hv : Valid ι (existsDistinctEqv (vars.map atom)) := h.symm ▸ hm
  have hpig : Valid ι (pigeonholeFormula vars) := fun v =>
    eval_imp_true_of_isDet v
      (congrArg TruthValue.isDet (eval_listIndet v (vars.map atom)))
      (congrArg TruthValue.isDet (eval_existsDistinctEqv v (vars.map atom)))
      fun _ => hv v
  exact not_valid_pigeonholeFormula_of_infinite (ι := ι) vars hpig

/-- No finite indeterminate domain validates the same formulas as an infinite indeterminate domain
[Dugundji1940]. -/
theorem valid_ne_valid_of_infinite_finite [DecidableEq ι] [DecidableEq κ] [Infinite ι]
    [Finite κ] :
    (Valid ι : Formula ℕ → Prop) ≠ Valid κ := by
  let _ : Fintype κ := Fintype.ofFinite κ
  intro h
  exact valid_ne_logicalMatrix_valid (ι := ι) (LogicalMatrix.truthValue κ)
    (h.trans (funext fun φ => propext (LogicalMatrix.valid_truthValue (ι := κ) φ).symm))

/-- The infinite-valued logic differs from every finite-subdomain logic `ValidIn U`. -/
theorem valid_ne_validIn_of_finite [DecidableEq ι] [Infinite ι] (U : Set ι) (hU : U.Finite) :
    (Valid ι : Formula ℕ → Prop) ≠ ValidIn U := fun h => by
  have : Finite U := hU.to_subtype
  exact valid_ne_valid_of_infinite_finite (ι := ι) (κ := U)
    (funext fun φ => (congrFun h φ).trans (propext (validIn_iff_valid_subtype U φ)))

end Formula

end Cslib.Logic.Paraconsistent
