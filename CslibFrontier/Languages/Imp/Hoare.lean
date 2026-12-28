/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Imp.Semantics

/-!
# Partial-Correctness Hoare Logic for IMP

This module defines semantic partial-correctness validity (`ValidTriple`), a five-rule inductive
Hoare proof system (`Hoare`), and the semantic weakest liberal precondition (`wlp`) for the
imperative language `IMP`, and proves soundness, fuel-bounded execution soundness, and semantic
relative completeness.

Assertions are shallowly embedded Lean predicates `State → Prop`, and the rule of consequence uses
implication in the meta-logic. Consequently, expressiveness of `wlp` holds directly in Lean
without encoding a syntactic first-order assertion language (unlike Cook's syntactic relative
completeness theorem). `IMP` uses a one-armed conditional (`Stmt.ifThen b s`), derived no-op
(`Stmt.noop`), finite-support integer states (`State`), and totalized integer division in
`evalAExp`.

## Main definitions

* `Cslib.Languages.Imp.ValidTriple`: semantic partial-correctness validity of a Hoare triple.
* `Cslib.Languages.Imp.Hoare`: inductive partial-correctness Hoare proof system for `IMP`.
* `Cslib.Languages.Imp.wlp`: semantic weakest liberal precondition of a statement and postcondition.

## Main results

* `Cslib.Languages.Imp.Hoare.sound`: soundness of `Hoare` with respect to `EvalStmt`.
* `Cslib.Languages.Imp.Hoare.execStmt`: soundness of `Hoare` transported to `execStmt`.
* `Cslib.Languages.Imp.hoare_wlp`: every statement is derivable from its weakest liberal
  precondition.
* `Cslib.Languages.Imp.Hoare.complete`: semantic relative completeness of `Hoare`.
* `Cslib.Languages.Imp.hoare_iff_validTriple`, `Cslib.Languages.Imp.hoare_iff_all_execStmt`:
  three-way equivalence between `Hoare` derivability, big-step validity, and validity over all
  terminating `execStmt` runs.

## References

* [Hoare1969]: C. A. R. Hoare, *An Axiomatic Basis for Computer Programming*, 1969.
* [Cook1978]: S. A. Cook, *Soundness and Completeness of an Axiom System for Program
  Verification*, 1978.
* [Winskel1993]: G. Winskel, *The Formal Semantics of Programming Languages: An Introduction*,
  Chapters 6 and 7, 1993 (see also Cornell CS 4110 lecture notes on axiomatic semantics).
-/

public section

namespace Cslib.Languages.Imp

/-! ### Semantic validity and syntactic Hoare proof system -/

/-- Semantic partial-correctness validity: whenever precondition `P` holds in state `σ` and
statement `c` terminates in state `τ`, postcondition `Q` holds in `τ`. -/
@[expose]
def ValidTriple (P : State → Prop) (c : Stmt) (Q : State → Prop) : Prop :=
  ∀ σ τ, P σ → EvalStmt c σ τ → Q τ

/-- Inductive partial-correctness Hoare proof system for `IMP`.

Assertions are shallowly embedded predicates `State → Prop` and the consequence rule uses
implication in Lean. Because `IMP` conditionals are one-armed (`Stmt.ifThen b s`), the
conditional rule pairs a Hoare derivation for the true branch with a pointwise implication when
the guard evaluates to `false`. -/
inductive Hoare : (State → Prop) → Stmt → (State → Prop) → Prop
  /-- Assignment axiom: `{Q[v ↦ e]} v := e {Q}`. -/
  | assign (v : ℕ) (e : AExp) (Q : State → Prop) :
      Hoare (fun σ => Q (σ.set v (evalAExp σ e))) (.assign v e) Q
  /-- Sequential composition rule. -/
  | seq {P R Q : State → Prop} {s₁ s₂ : Stmt} :
      Hoare P s₁ R → Hoare R s₂ Q → Hoare P (.seq s₁ s₂) Q
  /-- One-armed conditional rule: the body satisfies `Q` when `b` holds, and `P` already implies
  `Q` when `b` is false. -/
  | ifThen {P Q : State → Prop} {b : BExp} {s : Stmt} :
      Hoare (fun σ => P σ ∧ evalBExp σ b = true) s Q →
      (∀ σ, P σ → evalBExp σ b = false → Q σ) →
      Hoare P (.ifThen b s) Q
  /-- Partial-correctness `while` loop rule for an invariant `I`. -/
  | whileDo {I : State → Prop} {b : BExp} {s : Stmt} :
      Hoare (fun σ => I σ ∧ evalBExp σ b = true) s I →
      Hoare I (.whileDo b s) (fun σ => I σ ∧ evalBExp σ b = false)
  /-- Rule of consequence (precondition strengthening and postcondition weakening). -/
  | consequence {P P' Q' Q : State → Prop} {c : Stmt} :
      (∀ σ, P σ → P' σ) → Hoare P' c Q' → (∀ σ, Q' σ → Q σ) → Hoare P c Q

/-! ### Weakest liberal precondition -/

/-- Semantic weakest liberal precondition: `wlp c Q σ` holds iff every terminating big-step
execution of `c` from `σ` ends in a state satisfying `Q`. -/
@[expose]
def wlp (c : Stmt) (Q : State → Prop) (σ : State) : Prop :=
  ∀ τ, EvalStmt c σ τ → Q τ

/-- Weakest liberal precondition of an assignment. -/
@[simp, scoped grind =]
theorem wlp_assign (v : ℕ) (e : AExp) (Q : State → Prop) (σ : State) :
    wlp (.assign v e) Q σ ↔ Q (σ.set v (evalAExp σ e)) := by
  constructor
  · intro h
    exact h _ (EvalStmt.assign v e σ)
  · intro h τ heval
    cases heval
    exact h

/-- Weakest liberal precondition of `Stmt.noop`. -/
@[simp, scoped grind =]
theorem wlp_noop (Q : State → Prop) (σ : State) :
    wlp Stmt.noop Q σ ↔ Q σ := by
  simp [Stmt.noop]

/-- Weakest liberal precondition of sequential composition. -/
@[simp, scoped grind =]
theorem wlp_seq (s₁ s₂ : Stmt) (Q : State → Prop) (σ : State) :
    wlp (.seq s₁ s₂) Q σ ↔ wlp s₁ (wlp s₂ Q) σ := by
  constructor
  · intro h τ h₁ π h₂
    exact h π (EvalStmt.seq h₁ h₂)
  · intro h π heval
    cases heval with
    | seq h₁ h₂ => exact h _ h₁ π h₂

/-- Weakest liberal precondition of a one-armed conditional. -/
@[simp, scoped grind =]
theorem wlp_ifThen (b : BExp) (s : Stmt) (Q : State → Prop) (σ : State) :
    wlp (.ifThen b s) Q σ ↔ if evalBExp σ b then wlp s Q σ else Q σ := by
  cases hb : evalBExp σ b with
  | true =>
    simp only [↓reduceIte]
    constructor
    · intro h τ hs
      exact h τ (EvalStmt.ifTrue hb hs)
    · intro h τ heval
      cases heval with
      | ifTrue _ hs => exact h τ hs
      | ifFalse hb' => cases hb.symm.trans hb'
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      exact h σ (EvalStmt.ifFalse hb)
    · intro h τ heval
      cases heval with
      | ifTrue hb' _ => cases hb.symm.trans hb'
      | ifFalse _ => exact h

/-- Fixed-point unfolding of `wlp` for a `while` loop. -/
theorem wlp_whileDo_iff (b : BExp) (s : Stmt) (Q : State → Prop) (σ : State) :
    wlp (.whileDo b s) Q σ ↔ if evalBExp σ b then wlp s (wlp (.whileDo b s) Q) σ else Q σ := by
  cases hb : evalBExp σ b with
  | true =>
    simp only [↓reduceIte]
    constructor
    · intro h τ hs π hrest
      exact h π (EvalStmt.whileTrue hb hs hrest)
    · intro h π heval
      cases heval with
      | whileFalse hb' => cases hb.symm.trans hb'
      | whileTrue _ hs hrest => exact h _ hs π hrest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h
      exact h σ (EvalStmt.whileFalse hb)
    · intro h π heval
      cases heval with
      | whileFalse _ => exact h
      | whileTrue hb' _ _ => cases hb.symm.trans hb'

/-- Semantic validity of `{P} c {Q}` is equivalent to `P` implying `wlp c Q` pointwise. -/
theorem validTriple_iff_imp_wlp {P Q : State → Prop} {c : Stmt} :
    ValidTriple P c Q ↔ ∀ σ, P σ → wlp c Q σ :=
  ⟨fun h σ hP τ heval => h σ τ hP heval, fun h σ τ hP heval => h σ hP τ heval⟩

/-- `wlp c Q σ` holds iff every terminating fuel-bounded execution of `c` from `σ` satisfies `Q`. -/
theorem wlp_iff_all_execStmt {c : Stmt} {Q : State → Prop} {σ : State} :
    wlp c Q σ ↔ ∀ fuel τ, execStmt fuel c σ = some τ → Q τ := by
  constructor
  · intro h fuel τ he
    exact h τ (evalStmt_iff_exists_execStmt.mpr ⟨fuel, he⟩)
  · intro h τ heval
    obtain ⟨fuel, he⟩ := evalStmt_iff_exists_execStmt.mp heval
    exact h fuel τ he

/-- Semantic validity of `{P} c {Q}` is equivalent to every successful fuel-bounded execution of
`c` from a state satisfying `P` ending in a state satisfying `Q`. -/
theorem validTriple_iff_all_execStmt {P Q : State → Prop} {c : Stmt} :
    ValidTriple P c Q ↔ ∀ fuel σ τ, P σ → execStmt fuel c σ = some τ → Q τ := by
  rw [validTriple_iff_imp_wlp]
  simp only [wlp_iff_all_execStmt]
  exact ⟨fun h fuel σ τ hP he => h σ hP fuel τ he, fun h σ hP fuel τ he => h fuel σ τ hP he⟩

/-! ### Derived Hoare rules -/

/-- Precondition strengthening derived from `Hoare.consequence`. -/
theorem Hoare.consequence_pre {P P' Q : State → Prop} {c : Stmt}
    (hpre : ∀ σ, P σ → P' σ) (hc : Hoare P' c Q) : Hoare P c Q :=
  Hoare.consequence hpre hc fun _ h => h

/-- Postcondition weakening derived from `Hoare.consequence`. -/
theorem Hoare.consequence_post {P Q' Q : State → Prop} {c : Stmt}
    (hc : Hoare P c Q') (hpost : ∀ σ, Q' σ → Q σ) : Hoare P c Q :=
  Hoare.consequence (fun _ h => h) hc hpost

/-- Derived Hoare axiom for the no-op statement `Stmt.noop`. -/
theorem Hoare.noop (P : State → Prop) : Hoare P Stmt.noop P :=
  Hoare.consequence_pre (fun σ h => by simpa [evalAExp] using h) (Hoare.assign 0 (.var 0) P)

/-! ### Soundness and semantic relative completeness -/

/-- Soundness of Hoare logic with respect to big-step operational semantics `EvalStmt`. -/
theorem Hoare.sound {P Q : State → Prop} {c : Stmt} (h : Hoare P c Q) :
    ValidTriple P c Q := by
  induction h with
  | assign v e Q =>
    intro σ τ hP heval
    cases heval
    exact hP
  | seq _ _ ih₁ ih₂ =>
    intro σ τ hP heval
    cases heval with
    | seq h₁ h₂ => exact ih₂ _ τ (ih₁ σ _ hP h₁) h₂
  | ifThen _ hfalse ih =>
    intro σ τ hP heval
    cases heval with
    | ifTrue hb hs => exact ih σ τ ⟨hP, hb⟩ hs
    | ifFalse hb => exact hfalse σ hP hb
  | @whileDo I b _ _ ih =>
    intro σ τ hI heval
    refine evalStmt_while_ind
      (motive := fun σ' τ' => I σ' → I τ' ∧ evalBExp τ' b = false)
      heval (fun hb hI' => ⟨hI', hb⟩)
      (fun hb hs _ ihLoop hI' => ihLoop (ih _ _ ⟨hI', hb⟩ hs)) hI
  | consequence hpre _ hpost ih =>
    intro σ τ hP heval
    exact hpost τ (ih σ τ (hpre σ hP) heval)

/-- Soundness of Hoare logic transported to the fuel-bounded evaluator `execStmt`. -/
theorem Hoare.execStmt {P Q : State → Prop} {c : Stmt} {fuel : ℕ} {σ τ : State}
    (h : Hoare P c Q) (hP : P σ) (he : execStmt fuel c σ = some τ) : Q τ :=
  h.sound σ τ hP (evalStmt_iff_exists_execStmt.mpr ⟨fuel, he⟩)

/-- Every statement satisfies the Hoare triple starting from its weakest liberal precondition. -/
theorem hoare_wlp (c : Stmt) (Q : State → Prop) : Hoare (wlp c Q) c Q := by
  induction c generalizing Q with
  | assign v e =>
    exact Hoare.consequence_pre (fun σ h => (wlp_assign v e Q σ).mp h) (Hoare.assign v e Q)
  | seq s₁ s₂ ih₁ ih₂ =>
    exact Hoare.consequence_pre (fun σ h => (wlp_seq s₁ s₂ Q σ).mp h)
      (Hoare.seq (ih₁ (wlp s₂ Q)) (ih₂ Q))
  | ifThen b s ih =>
    refine Hoare.ifThen ?_ ?_
    · refine Hoare.consequence_pre (fun σ ⟨hw, hb⟩ => ?_) (ih Q)
      simpa [wlp_ifThen, hb] using hw
    · intro σ hw hb
      simpa [wlp_ifThen, hb] using hw
  | whileDo b s ih =>
    refine Hoare.consequence_post (Hoare.whileDo ?_) ?_
    · refine Hoare.consequence_pre (fun σ ⟨hw, hb⟩ => ?_) (ih (wlp (.whileDo b s) Q))
      have hw' := (wlp_whileDo_iff b s Q σ).mp hw
      simpa [hb] using hw'
    · intro σ ⟨hw, hb⟩
      have hw' := (wlp_whileDo_iff b s Q σ).mp hw
      simpa [hb] using hw'

/-- Semantic relative completeness of Hoare logic for shallowly embedded `State → Prop`
assertions. -/
theorem Hoare.complete {P Q : State → Prop} {c : Stmt} (h : ValidTriple P c Q) :
    Hoare P c Q :=
  Hoare.consequence_pre (validTriple_iff_imp_wlp.mp h) (hoare_wlp c Q)

/-- Hoare derivability is equivalent to semantic partial-correctness validity. -/
theorem hoare_iff_validTriple {P Q : State → Prop} {c : Stmt} :
    Hoare P c Q ↔ ValidTriple P c Q :=
  ⟨Hoare.sound, Hoare.complete⟩

/-- Hoare derivability is equivalent to postcondition preservation across all terminating
fuel-bounded executions of `execStmt`. -/
theorem hoare_iff_all_execStmt {P Q : State → Prop} {c : Stmt} :
    Hoare P c Q ↔ ∀ fuel σ τ, P σ → execStmt fuel c σ = some τ → Q τ :=
  hoare_iff_validTriple.trans validTriple_iff_all_execStmt

end Cslib.Languages.Imp
