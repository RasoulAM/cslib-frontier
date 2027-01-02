/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.BitReachability.Formula
public import CslibFrontier.Logics.FirstOrder.Ordered.Successor

/-!
# Eliminating built-in BIT, order, and numeric constants from FO(TC) and FO(DTC)

This module lifts the positive three-register BIT test of
`CslibFrontier.Logics.FirstOrder.Ordered.BitReachability` and
`CslibFrontier.Logics.FirstOrder.Ordered.BitReachability.Formula` (merged in PR #23642) to a
whole-formula translation `elimNumeric`. Given any target vocabulary `L'` equipped with an input
embedding `g : L →ᴸ L'` and a first-order formula `S : L'.Formula (Fin 2)` defining non-wrapping
successor `y = x + 1` on `Fin n` (`2 ≤ n`), `elimNumeric g S` translates any
`Operator.Formula (language L) TC.shape Γ α` to `Operator.Formula L' TC.shape Γ α`, eliminating
`BIT`, `≤`, `0`, `1`, and `max`.

Three fresh variables introduced once at the top level hold the canonical constants `(0, 1, max)`,
characterized in first-order logic from `S` by having no predecessor, being the successor of zero,
and having no successor. Every term of `language L` maps directly into `L'` by substituting those
three variables for the nullary numeric constants. Negations are pushed down by a polarity flag so
that:
* both `BIT(x, i)` and `¬ BIT(x, i)` translate to `BitReachability.formula S _ _ pol`, which is
  positive in its single deterministic closure;
* `x ≤ y` translates to the width-1 deterministic closure of `S`, and `¬ (x ≤ y)` translates to
  `x ≠ y ∧ y ≤ x`, which is likewise positive and deterministic.

Because both the successor step and `BitReachability.Step` are right-unique, the same translated
formula preserves truth simultaneously under ordinary transitive closure (`TC.interpretation`) and
deterministic transitive closure (`DTC.interpretation`), and preserves closure positivity
(`TC.Positive φ true → TC.Positive (elimNumeric g S φ) true`).

Specializing to `Ordered.succLanguage L` yields `elimNumericToSucc`, and `succToOrdered` translates
in the reverse direction via `Ordered.elimSucc`.

## Main definitions

* `Cslib.Logic.FO.Ordered.BitElimination.elimNumeric`: eliminate `BIT`, `≤`, `0`, `1`, and `max`
  into any target vocabulary with an input embedding and a first-order successor formula.
* `Cslib.Logic.FO.Ordered.BitElimination.elimNumericToSucc`: specialization to the pure successor
  vocabulary `Ordered.succLanguage L`.
* `Cslib.Logic.FO.Ordered.BitElimination.succToOrdered`: reverse translation from
  `Ordered.succLanguage L` to `Ordered.language L` via `Ordered.elimSucc`.

## Main results

* `Cslib.Logic.FO.Ordered.BitElimination.positive_elimNumeric`,
  `Cslib.Logic.FO.Ordered.BitElimination.positive_elimNumericToSucc`: closure positivity is
  preserved.
* `Cslib.Logic.FO.Ordered.BitElimination.realize_elimNumeric_tc`,
  `Cslib.Logic.FO.Ordered.BitElimination.realize_elimNumeric_dtc`: semantic preservation on
  `Fin n` (`2 ≤ n`) under both `TC.interpretation` and `DTC.interpretation`.
* `Cslib.Logic.FO.Ordered.BitElimination.realize_elimNumericToSucc_tc`,
  `Cslib.Logic.FO.Ordered.BitElimination.realize_elimNumericToSucc_dtc`: semantic preservation for
  the pure successor vocabulary `Ordered.succLanguage L`.
* `Cslib.Logic.FO.Ordered.BitElimination.positive_succToOrdered`,
  `Cslib.Logic.FO.Ordered.BitElimination.realize_succToOrdered`: polarity and semantic preservation
  for the reverse translation.

## References

* [N. Immerman, *Languages That Capture Complexity Classes*][Immerman1987], Lemma 3.2 (defining
  order and BIT from successor via positive/deterministic transitive closure), Theorem 3.1, and
  Theorem 4.2.
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988],
  Corollary 3.
-/

public section

universe u v u' v' w

open FirstOrder Language Relation

namespace Cslib.Logic.FO.Ordered.BitElimination

section Translation

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

/-- First-order characterization of the canonical constants `(0, 1, max)` in the right `Fin 3`
variables, using only the successor formula `S`. -/
private noncomputable def constantsGuard {α : Type w} (S : L'.Formula (Fin 2)) :
    L'.Formula (α ⊕ Fin 3) :=
  (Formula.iExs (Fin 1) (S.relabel ![.inr 0, .inl (.inr 0)])).not ⊓
    (S.relabel ![.inr 0, .inr 1] ⊓
      (Formula.iExs (Fin 1) (S.relabel ![.inl (.inr 2), .inr 0])).not)

/-- Replace numeric constants by the three bound constant variables and map input functions along
`g`. -/
private def elimTerm (g : L →ᴸ L') {α : Type w} :
    (language L).Term α → L'.Term (α ⊕ Fin 3)
  | .var a => .var (.inl a)
  | .func (.inl f) ts => .func (g.onFunction f) (fun i => elimTerm g (ts i))
  | .func (.inr .zero) _ => .var (.inr 0)
  | .func (.inr .one) _ => .var (.inr 1)
  | .func (.inr .max) _ => .var (.inr 2)

/-- Width-1 closure of `S`, defining `s ≤ t` under both `TC` and `DTC` interpretations. -/
private def leFormula {Γ : List ℕ} {α : Type w} (S : L'.Formula (Fin 2)) (s t : L'.Term α) :
    Operator.Formula L' TC.shape Γ α :=
  TC.tc (k := 1) (.ofFO (S.relabel ![.inr 0, .inr 1])) (TC.pair ![s] ![t])

/-- Polarity-aware positive order test: `s ≤ t` at `true`, `s ≠ t ∧ t ≤ s` at `false`. -/
private def elimLe {Γ : List ℕ} {α : Type w} (S : L'.Formula (Fin 2)) (s t : L'.Term α)
    (pol : Bool) : Operator.Formula L' TC.shape Γ α :=
  if pol then leFormula S s t
  else .conj (.ofFO (∼(Term.equal s t))) (leFormula S t s)

private def liftAll {α : Type w} {m : ℕ} :
    (α ⊕ Fin (m + 1)) ⊕ Fin 3 → Option ((α ⊕ Fin m) ⊕ Fin 3)
  | .inl (.inl a) => some (.inl (.inl a))
  | .inl (.inr i) => Fin.lastCases none (fun j => some (.inl (.inr j))) i
  | .inr c => some (.inr c)

/-- Polarity-aware translation of an arbitrary bounded first-order formula of `language L` into
positive `FO(TC)` over `L'` with the three constant variables in scope. -/
private noncomputable def elimBoundedFO (g : L →ᴸ L') (S : L'.Formula (Fin 2))
    {Γ : List ℕ} {α : Type w} :
    {m : ℕ} → (language L).BoundedFormula α m → Bool →
      Operator.Formula L' TC.shape Γ ((α ⊕ Fin m) ⊕ Fin 3)
  | _, .falsum, pol => if pol then .ofFO ⊥ else .ofFO ⊤
  | _, .equal s t, pol =>
    let e := Term.equal (elimTerm g s) (elimTerm g t)
    if pol then .ofFO e else .ofFO (∼e)
  | _, .rel (.inl R) ts, pol =>
    let a := Relations.formula (g.onRelation R) (fun i => elimTerm g (ts i))
    if pol then .ofFO a else .ofFO (∼a)
  | _, .rel (.inr .le) ts, pol =>
    elimLe S (elimTerm g (ts 0)) (elimTerm g (ts 1)) pol
  | _, .rel (.inr .bit) ts, pol =>
    BitReachability.formula S (elimTerm g (ts 0)) (elimTerm g (ts 1)) pol
  | _, .imp φ ψ, true =>
    Operator.Formula.disj (elimBoundedFO g S φ false) (elimBoundedFO g S ψ true)
  | _, .imp φ ψ, false =>
    Operator.Formula.conj (elimBoundedFO g S φ true) (elimBoundedFO g S ψ false)
  | _, .all φ, true =>
    Operator.Formula.all ((elimBoundedFO g S φ true).relabel liftAll)
  | _, .all φ, false =>
    Operator.Formula.ex ((elimBoundedFO g S φ false).relabel liftAll)

private def liftOption {α : Type w} : Option α ⊕ Fin 3 → Option (α ⊕ Fin 3)
  | .inl none => none
  | .inl (some a) => some (.inl a)
  | .inr c => some (.inr c)

private def liftOp {α : Type w} {k : ℕ} :
    (α ⊕ Fin (2 * k)) ⊕ Fin 3 → (α ⊕ Fin 3) ⊕ Fin (2 * k)
  | .inl (.inl a) => .inl (.inl a)
  | .inl (.inr i) => .inr i
  | .inr c => .inl (.inr c)

/-- Polarity-aware translation of an operator formula of `language L` with the three constant
variables in scope. At `pol = true` it translates `φ`; at `pol = false` it translates `¬ φ`. -/
private noncomputable def elimBody (g : L →ᴸ L') (S : L'.Formula (Fin 2)) :
    {Γ : List ℕ} → {α : Type w} → Operator.Formula (language L) TC.shape Γ α → Bool →
      Operator.Formula L' TC.shape Γ (α ⊕ Fin 3)
  | _, _, .ofFO φ, pol =>
    (elimBoundedFO g S φ pol).relabel (Sum.map (Sum.elim id Fin.elim0) id)
  | _, _, .rel r args, true =>
    .rel r (fun i => elimTerm g (args i))
  | _, _, .rel r args, false =>
    .neg (.rel r (fun i => elimTerm g (args i)))
  | _, _, .neg φ, pol =>
    elimBody g S φ (!pol)
  | _, _, .conj φ ψ, true =>
    .conj (elimBody g S φ true) (elimBody g S ψ true)
  | _, _, .conj φ ψ, false =>
    Operator.Formula.disj (elimBody g S φ false) (elimBody g S ψ false)
  | _, _, .ex φ, true =>
    .ex ((elimBody g S φ true).relabel liftOption)
  | _, _, .ex φ, false =>
    Operator.Formula.all ((elimBody g S φ false).relabel liftOption)
  | _, _, .op k body args, true =>
    TC.tc (k := k) ((elimBody g S (body ⟨0, Nat.one_pos⟩) true).relabel liftOp)
      (fun i => elimTerm g (args i))
  | _, _, .op k body args, false =>
    .neg (TC.tc (k := k) ((elimBody g S (body ⟨0, Nat.one_pos⟩) true).relabel liftOp)
      (fun i => elimTerm g (args i)))

/-- Eliminate built-in `BIT`, `≤`, `0`, `1`, and `max` from an `FO(TC)` / `FO(DTC)` formula over
`Ordered.language L`, targeting any vocabulary `L'` with an input embedding `g : L →ᴸ L'` and a
first-order successor formula `S : L'.Formula (Fin 2)`. -/
noncomputable def elimNumeric (g : L →ᴸ L') (S : L'.Formula (Fin 2))
    {Γ : List ℕ} {α : Type w} (φ : Operator.Formula (language L) TC.shape Γ α) :
    Operator.Formula L' TC.shape Γ α :=
  Operator.Formula.exs 3 (.conj (.ofFO (constantsGuard S)) (elimBody g S φ true))

private theorem positive_elimBoundedFO (g : L →ᴸ L') (S : L'.Formula (Fin 2))
    {Γ : List ℕ} {α : Type w} {m : ℕ} (φ : (language L).BoundedFormula α m) (pol : Bool) :
    TC.Positive (elimBoundedFO (Γ := Γ) g S φ pol) true := by
  induction φ generalizing pol with
  | falsum => cases pol <;> trivial
  | equal s t => cases pol <;> trivial
  | rel R ts =>
    rcases R with R | R
    · cases pol <;> trivial
    · cases R with
      | le =>
        cases pol
        · exact ⟨trivial, rfl, trivial⟩
        · exact ⟨rfl, trivial⟩
      | bit => exact BitReachability.positive_formula S _ _ pol
  | imp φ ψ ihφ ihψ =>
    cases pol
    · exact ⟨ihφ true, ihψ false⟩
    · exact ⟨ihφ false, ihψ true⟩
  | all φ ih =>
    cases pol
    · exact (TC.positive_relabel _ _ true).mpr (ih false)
    · exact (TC.positive_relabel _ _ true).mpr (ih true)

private theorem positive_elimBody (g : L →ᴸ L') (S : L'.Formula (Fin 2))
    {Γ : List ℕ} {α : Type w} (φ : Operator.Formula (language L) TC.shape Γ α) (pol : Bool)
    (h : TC.Positive φ pol) :
    TC.Positive (elimBody g S φ pol) true := by
  induction φ generalizing pol with
  | ofFO φ => exact (TC.positive_relabel _ _ true).mpr (positive_elimBoundedFO g S φ pol)
  | rel r args => cases pol <;> trivial
  | neg φ ih => exact ih (!pol) h
  | conj φ ψ ihφ ihψ =>
    cases pol
    · exact ⟨ihφ false h.1, ihψ false h.2⟩
    · exact ⟨ihφ true h.1, ihψ true h.2⟩
  | ex φ ih =>
    cases pol
    · exact (TC.positive_relabel _ _ true).mpr (ih false h)
    · exact (TC.positive_relabel _ _ true).mpr (ih true h)
  | op k body args ih =>
    cases pol
    · exact Bool.noConfusion h.1
    · exact ⟨rfl, (TC.positive_relabel _ _ true).mpr (ih ⟨0, Nat.one_pos⟩ true h.2)⟩

/-- `elimNumeric` preserves syntactic closure positivity. -/
theorem positive_elimNumeric (g : L →ᴸ L') (S : L'.Formula (Fin 2))
    {Γ : List ℕ} {α : Type w} {φ : Operator.Formula (language L) TC.shape Γ α}
    (h : TC.Positive φ true) :
    TC.Positive (elimNumeric g S φ) true := by
  rw [elimNumeric, TC.positive_exs]
  exact ⟨trivial, positive_elimBody g S φ true h⟩

end Translation

section Semantics

variable {L : Language.{u, v}} {L' : Language.{u', v'}}
variable {n : ℕ} [L.Structure (Fin n)] [L'.Structure (Fin n)]

private theorem realize_constantsGuard {α : Type w} {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    (v : α → Fin n) (cs : Fin 3 → Fin n) :
    (constantsGuard S).Realize (Sum.elim v cs) ↔
      (cs 0).val = 0 ∧ (cs 1).val = 1 ∧ (cs 2).val = n - 1 := by
  simp only [constantsGuard, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_relabel, hs, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hz, ho, hm⟩
    have h0 : (cs 0).val = 0 := by
      by_contra hne
      exact hz ⟨fun _ => ⟨(cs 0).val - 1, by omega⟩,
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)).symm⟩
    have h2 : (cs 2).val = n - 1 := by
      by_contra hne
      exact hm ⟨fun _ => ⟨(cs 2).val + 1, by omega⟩, rfl⟩
    exact ⟨h0, by omega, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun ⟨w, hw⟩ => by omega, by omega, fun ⟨w, hw⟩ => ?_⟩
    have := (w 0).isLt
    omega

private def succStep (u w : Fin 1 → Fin n) : Prop :=
  (w 0).val = (u 0).val + 1

private theorem rightUnique_succStep : Relator.RightUnique (succStep (n := n)) := by
  intro u w₁ w₂ h₁ h₂
  funext i
  rw [Fin.eq_zero i]
  exact Fin.ext (h₁.trans h₂.symm)

private theorem reflTransGen_succStep_iff (a b : Fin n) :
    ReflTransGen succStep ![a] ![b] ↔ a ≤ b := by
  constructor
  · intro h
    have aux : ∀ {u w : Fin 1 → Fin n}, ReflTransGen succStep u w → u 0 ≤ w 0 := by
      intro u w huw
      induction huw with
      | refl => exact le_rfl
      | tail _ hstep ih =>
        exact ih.trans (Nat.le_of_lt (hstep ▸ Nat.lt_succ_self _))
    exact aux h
  · intro hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have : b = a := Fin.ext (by omega)
      subst this
      exact .refl
    | succ d ih =>
      let prev : Fin n := ⟨a.val + d, by omega⟩
      have hprev : a ≤ prev := Nat.le_add_right a.val d
      have hstep : succStep ![prev] ![b] := by
        change b.val = (a.val + d) + 1
        omega
      exact (ih prev hprev rfl).tail hstep

private theorem realize_leBody {α : Type w} {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    (v : α → Fin n) (us ws : Fin 1 → Fin n) :
    (S.relabel ![.inr 0, .inr 1]).Realize (Sum.elim v (TC.pair us ws)) ↔ succStep us ws := by
  simp only [Formula.realize_relabel, hs, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Sum.elim_inr]
  rfl

private theorem realize_leFormula {Γ : List ℕ} {α : Type w} {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    {I : Operator.Interpretation TC.shape (Fin n)}
    (hI : I = TC.interpretation ∨ I = DTC.interpretation)
    (s t : L'.Term α) (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (leFormula S s t).Realize I ρ v ↔ s.realize v ≤ t.realize v := by
  have hsing (x : L'.Term α) :
      (fun i : Fin 1 => ((![x] : Fin 1 → L'.Term α) i).realize v) = ![x.realize v] :=
    funext (Fin.forall_fin_one.mpr rfl)
  rcases hI with rfl | rfl
  · simp only [leFormula, TC.realize_tc_pair, Operator.Formula.realize_ofFO,
      realize_leBody hs, hsing]
    exact reflTransGen_succStep_iff _ _
  · simp only [leFormula, DTC.realize_tc_pair, Operator.Formula.realize_ofFO,
      realize_leBody hs, DTC.deterministicReduct_eq_self rightUnique_succStep, hsing]
    exact reflTransGen_succStep_iff _ _

private theorem realize_elimLe {Γ : List ℕ} {α : Type w} {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    {I : Operator.Interpretation TC.shape (Fin n)}
    (hI : I = TC.interpretation ∨ I = DTC.interpretation)
    (s t : L'.Term α) (pol : Bool) (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimLe S s t pol).Realize I ρ v ↔
      if pol then s.realize v ≤ t.realize v else ¬ (s.realize v ≤ t.realize v) := by
  cases pol
  · simp only [elimLe, Bool.false_eq_true, ite_false, Operator.Formula.realize_conj,
      Operator.Formula.realize_ofFO, Formula.Realize, BoundedFormula.realize_not, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
      realize_leFormula hs hI, Fin.ext_iff, Fin.le_def]
    omega
  · exact realize_leFormula hs hI s t ρ v

private theorem realize_bitFormula {Γ : List ℕ} {α : Type w} {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    {I : Operator.Interpretation TC.shape (Fin n)}
    (hI : I = TC.interpretation ∨ I = DTC.interpretation)
    (s t : L'.Term α) (pol : Bool) (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (BitReachability.formula S s t pol).Realize I ρ v ↔
      if pol then (s.realize v).val.testBit (t.realize v).val = true
      else ¬ ((s.realize v).val.testBit (t.realize v).val = true) := by
  have h : (BitReachability.formula S s t pol).Realize I ρ v ↔
      (s.realize v).val.testBit (t.realize v).val = pol := by
    rcases hI with rfl | rfl
    · exact BitReachability.realize_formula_tc hs s t pol ρ v
    · exact BitReachability.realize_formula_dtc hs s t pol ρ v
  cases pol
  · exact h.trans Bool.eq_false_iff
  · exact h

private theorem comp_ofFO {α : Type w} (v : α → Fin n) (cs : Fin 3 → Fin n) :
    Sum.elim v cs ∘ Sum.map (Sum.elim id Fin.elim0) id = Sum.elim (Sum.elim v default) cs := by
  funext y
  rcases y with (a | i) | c
  · rfl
  · exact i.elim0
  · rfl

private theorem comp_liftAll {α : Type w} {m : ℕ} (v : α → Fin n) (xs : Fin m → Fin n)
    (cs : Fin 3 → Fin n) (x : Fin n) :
    (fun y => Option.elim (liftAll y) x (Sum.elim (Sum.elim v xs) cs)) =
      Sum.elim (Sum.elim v (Fin.snoc xs x)) cs := by
  funext y
  rcases y with (a | i) | c
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [liftAll, Fin.lastCases_last, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
        Fin.snoc_last]
    · simp only [liftAll, Fin.lastCases_castSucc, Option.elim_some, Sum.elim_inl, Sum.elim_inr,
        Fin.snoc_castSucc]
  · rfl

private theorem comp_liftOption {α : Type w} (v : α → Fin n) (cs : Fin 3 → Fin n) (x : Fin n) :
    (fun y => Option.elim (liftOption y) x (Sum.elim v cs)) =
      Sum.elim (fun o => Option.elim o x v) cs := by
  funext y
  rcases y with a | c
  · cases a <;> rfl
  · rfl

private theorem comp_liftOp {α : Type w} {k : ℕ} (v : α → Fin n) (cs : Fin 3 → Fin n)
    (xs : Fin (2 * k) → Fin n) :
    Sum.elim (Sum.elim v cs) xs ∘ liftOp = Sum.elim (Sum.elim v xs) cs := by
  funext y
  rcases y with (a | i) | c <;> rfl

variable [Fact (2 ≤ n)]

private theorem realize_elimTerm {α : Type w} {g : L →ᴸ L'} [g.IsExpansionOn (Fin n)]
    (t : (language L).Term α) (v : α → Fin n) (cs : Fin 3 → Fin n)
    (h0 : (cs 0).val = 0) (h1 : (cs 1).val = 1) (h2 : (cs 2).val = n - 1) :
    (elimTerm g t).realize (Sum.elim v cs) = t.realize v := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · simp only [elimTerm, Term.realize_func, g.map_onFunction]
      congr 1
      funext i
      exact ih i
    · cases f <;> apply Fin.ext
      · exact h0
      · exact h1
      · exact h2

private theorem realize_elimBoundedFO {Γ : List ℕ} {α : Type w} {g : L →ᴸ L'}
    [g.IsExpansionOn (Fin n)] {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    {I : Operator.Interpretation TC.shape (Fin n)}
    (hI : I = TC.interpretation ∨ I = DTC.interpretation)
    {m : ℕ} (φ : (language L).BoundedFormula α m) (pol : Bool)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) (xs : Fin m → Fin n)
    (cs : Fin 3 → Fin n) (h0 : (cs 0).val = 0) (h1 : (cs 1).val = 1) (h2 : (cs 2).val = n - 1) :
    (elimBoundedFO g S φ pol).Realize I ρ (Sum.elim (Sum.elim v xs) cs) ↔
      if pol then φ.Realize v xs else ¬ φ.Realize v xs := by
  induction φ generalizing pol with
  | falsum =>
    cases pol <;> simp only [elimBoundedFO, Bool.false_eq_true, ite_false, ite_true,
      Operator.Formula.realize_ofFO, Formula.realize_bot, Formula.realize_top] <;> tauto
  | equal s t =>
    cases pol <;> simp only [elimBoundedFO, Bool.false_eq_true, ite_false, ite_true,
      Operator.Formula.realize_ofFO, Formula.Realize, BoundedFormula.realize_not, Term.equal,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl,
      realize_elimTerm _ _ _ h0 h1 h2] <;> rfl
  | rel R ts =>
    rcases R with R | R
    · cases pol <;> simp only [elimBoundedFO, Bool.false_eq_true, ite_false, ite_true,
        Operator.Formula.realize_ofFO, Formula.realize_not, Formula.realize_rel,
        g.map_onRelation, realize_elimTerm _ _ _ h0 h1 h2] <;> rfl
    · cases R with
      | le => exact (realize_elimLe hs hI ..).trans (by
          simp only [realize_elimTerm _ _ _ h0 h1 h2]
          exact Iff.rfl)
      | bit => exact (realize_bitFormula hs hI ..).trans (by
          simp only [realize_elimTerm _ _ _ h0 h1 h2]
          exact Iff.rfl)
  | imp φ ψ ihφ ihψ =>
    cases pol <;> simp only [elimBoundedFO, Bool.false_eq_true, ite_false, ite_true,
      Operator.Formula.realize_conj, Operator.Formula.realize_disj, ihφ, ihψ,
      BoundedFormula.realize_imp] <;> tauto
  | all φ ih =>
    cases pol <;> simp only [elimBoundedFO, Bool.false_eq_true, ite_false, ite_true,
      Operator.Formula.realize_ex, Operator.Formula.realize_all, Operator.Formula.realize_relabel,
      Function.comp_def, comp_liftAll, ih, BoundedFormula.realize_all, not_forall]

private theorem realize_elimBody {Γ : List ℕ} {α : Type w} {g : L →ᴸ L'}
    [g.IsExpansionOn (Fin n)] {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    {I : Operator.Interpretation TC.shape (Fin n)}
    (hI : I = TC.interpretation ∨ I = DTC.interpretation)
    (φ : Operator.Formula (language L) TC.shape Γ α) (pol : Bool)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n)
    (cs : Fin 3 → Fin n) (h0 : (cs 0).val = 0) (h1 : (cs 1).val = 1) (h2 : (cs 2).val = n - 1) :
    (elimBody g S φ pol).Realize I ρ (Sum.elim v cs) ↔
      if pol then φ.Realize I ρ v else ¬ φ.Realize I ρ v := by
  induction φ generalizing pol with
  | ofFO φ =>
    simpa only [elimBody, Operator.Formula.realize_relabel, comp_ofFO,
      Operator.Formula.realize_ofFO, Formula.Realize] using
      realize_elimBoundedFO hs hI φ pol ρ v default cs h0 h1 h2
  | rel r args =>
    cases pol <;> simp only [elimBody, Bool.false_eq_true, ite_false, ite_true,
      Operator.Formula.realize_neg, Operator.Formula.realize_rel, realize_elimTerm _ _ _ h0 h1 h2]
  | neg φ ih =>
    cases pol <;> simp only [elimBody, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, ih, Operator.Formula.realize_neg, not_not]
  | conj φ ψ ihφ ihψ =>
    cases pol <;> simp only [elimBody, Bool.false_eq_true, ite_false, ite_true,
      Operator.Formula.realize_disj, Operator.Formula.realize_conj, ihφ, ihψ, not_and_or]
  | ex φ ih =>
    cases pol <;> simp only [elimBody, Bool.false_eq_true, ite_false, ite_true,
      Operator.Formula.realize_all, Operator.Formula.realize_ex, Operator.Formula.realize_relabel,
      Function.comp_def, comp_liftOption, ih, not_exists]
  | op k body args ih =>
    have htc : (TC.tc (k := k) ((elimBody g S (body ⟨0, Nat.one_pos⟩) true).relabel liftOp)
        (fun i => elimTerm g (args i))).Realize I ρ (Sum.elim v cs) ↔
        (Operator.Formula.op k body args).Realize I ρ v := iff_of_eq (congrArg₂ (I k)
      (funext fun i => funext fun δ => funext fun xs => by
        obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.eq_zero i
        exact propext ((Operator.Formula.realize_relabel ..).trans
          ((comp_liftOp v cs xs).symm ▸ ih ⟨0, Nat.one_pos⟩ true (δ.append ρ) (Sum.elim v xs))))
      (funext fun i => realize_elimTerm (args i) v cs h0 h1 h2))
    exact pol.casesOn (not_congr htc) htc

private theorem realize_elimNumeric {Γ : List ℕ} {α : Type w} {g : L →ᴸ L'}
    [g.IsExpansionOn (Fin n)] {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    {I : Operator.Interpretation TC.shape (Fin n)}
    (hI : I = TC.interpretation ∨ I = DTC.interpretation)
    (φ : Operator.Formula (language L) TC.shape Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimNumeric g S φ).Realize I ρ v ↔ φ.Realize I ρ v := by
  simp only [elimNumeric, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
    Operator.Formula.realize_ofFO, realize_constantsGuard hs]
  constructor
  · rintro ⟨cs, ⟨h0, h1, h2⟩, hbody⟩
    exact (realize_elimBody hs hI φ true ρ v cs h0 h1 h2).mp hbody
  · intro hφ
    have hn : 2 ≤ n := Fact.out
    let cs : Fin 3 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 1, by omega⟩]
    exact ⟨cs, ⟨rfl, rfl, rfl⟩,
      (realize_elimBody hs hI φ true ρ v cs rfl rfl rfl).mpr hφ⟩

/-- On `Fin n` with `2 ≤ n`, `elimNumeric` preserves truth under ordinary transitive closure
`TC.interpretation`. -/
theorem realize_elimNumeric_tc {Γ : List ℕ} {α : Type w} {g : L →ᴸ L'}
    [g.IsExpansionOn (Fin n)] {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    (φ : Operator.Formula (language L) TC.shape Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimNumeric g S φ).Realize TC.interpretation ρ v ↔ φ.Realize TC.interpretation ρ v :=
  realize_elimNumeric hs (Or.inl rfl) φ ρ v

/-- On `Fin n` with `2 ≤ n`, `elimNumeric` preserves truth under deterministic transitive closure
`DTC.interpretation`. -/
theorem realize_elimNumeric_dtc {Γ : List ℕ} {α : Type w} {g : L →ᴸ L'}
    [g.IsExpansionOn (Fin n)] {S : L'.Formula (Fin 2)}
    (hs : ∀ u : Fin 2 → Fin n, S.Realize u ↔ (u 1).val = (u 0).val + 1)
    (φ : Operator.Formula (language L) TC.shape Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimNumeric g S φ).Realize DTC.interpretation ρ v ↔ φ.Realize DTC.interpretation ρ v :=
  realize_elimNumeric hs (Or.inr rfl) φ ρ v

end Semantics

section Successor

variable {L : Language.{u, v}}

private def succAtom (L : Language.{u, v}) : (succLanguage L).Formula (Fin 2) :=
  Relations.formula₂ ((LHom.sumInr : succSymbols →ᴸ succLanguage L).onRelation .succ)
    (.var 0) (.var 1)

private theorem realize_succAtom {n : ℕ} [L.Structure (Fin n)] (u : Fin 2 → Fin n) :
    (succAtom L).Realize u ↔ (u 1).val = (u 0).val + 1 := by
  rw [succAtom, Formula.realize_rel₂]
  exact eq_comm

/-- Translate an `FO(TC)` / `FO(DTC)` formula over `Ordered.language L` into the pure successor
vocabulary `Ordered.succLanguage L`, eliminating `BIT`, `≤`, `0`, `1`, and `max`. -/
noncomputable def elimNumericToSucc {Γ : List ℕ} {α : Type w}
    (φ : Operator.Formula (language L) TC.shape Γ α) :
    Operator.Formula (succLanguage L) TC.shape Γ α :=
  elimNumeric LHom.sumInl (succAtom L) φ

/-- `elimNumericToSucc` preserves syntactic closure positivity. -/
theorem positive_elimNumericToSucc {Γ : List ℕ} {α : Type w}
    {φ : Operator.Formula (language L) TC.shape Γ α} (h : TC.Positive φ true) :
    TC.Positive (elimNumericToSucc φ) true :=
  positive_elimNumeric LHom.sumInl (succAtom L) h

/-- On `Fin n` with `2 ≤ n`, `elimNumericToSucc` preserves truth under `TC.interpretation`. -/
theorem realize_elimNumericToSucc_tc {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {Γ : List ℕ} {α : Type w} (φ : Operator.Formula (language L) TC.shape Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimNumericToSucc φ).Realize TC.interpretation ρ v ↔ φ.Realize TC.interpretation ρ v :=
  realize_elimNumeric_tc realize_succAtom φ ρ v

/-- On `Fin n` with `2 ≤ n`, `elimNumericToSucc` preserves truth under `DTC.interpretation`. -/
theorem realize_elimNumericToSucc_dtc {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {Γ : List ℕ} {α : Type w} (φ : Operator.Formula (language L) TC.shape Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimNumericToSucc φ).Realize DTC.interpretation ρ v ↔ φ.Realize DTC.interpretation ρ v :=
  realize_elimNumeric_dtc realize_succAtom φ ρ v

private def succTermToOrdered {α : Type w} :
    (succLanguage L).Term α → (language L).Term α
  | .var a => .var a
  | .func (.inl f) ts => .func (.inl f) (fun i => succTermToOrdered (ts i))
  | .func (.inr e) _ => Empty.elim e

private theorem realize_succTermToOrdered {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {α : Type w} (t : (succLanguage L).Term α) (v : α → Fin n) :
    (succTermToOrdered t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    rcases f with f | e
    · change Structure.funMap (L := L) f (fun i => (succTermToOrdered (ts i)).realize v) =
        Structure.funMap (L := L) f (fun i => (ts i).realize v)
      congr 1
      funext i
      exact ih i
    · exact Empty.elim e

/-- Translate an `FO(TC)` / `FO(DTC)` formula over `Ordered.succLanguage L` into
`Ordered.language L` by unfolding every successor atom via `Ordered.elimSucc`. -/
noncomputable def succToOrdered :
    {Γ : List ℕ} → {α : Type w} → Operator.Formula (succLanguage L) TC.shape Γ α →
      Operator.Formula (language L) TC.shape Γ α
  | _, _, .ofFO φ =>
    .ofFO (Ordered.elimSucc
      ((LHom.sumInl : succLanguage L →ᴸ language (succLanguage L)).onFormula φ))
  | _, _, .rel r args => .rel r (fun i => succTermToOrdered (args i))
  | _, _, .neg φ => .neg (succToOrdered φ)
  | _, _, .conj φ ψ => .conj (succToOrdered φ) (succToOrdered ψ)
  | _, _, .ex φ => .ex (succToOrdered φ)
  | _, _, .op k body args =>
    .op k (fun i => succToOrdered (body i)) (fun i => succTermToOrdered (args i))

/-- `succToOrdered` leaves closure polarity unchanged. -/
theorem positive_succToOrdered {Γ : List ℕ} {α : Type w}
    (φ : Operator.Formula (succLanguage L) TC.shape Γ α) (s : Bool) :
    TC.Positive (succToOrdered φ) s ↔ TC.Positive φ s := by
  induction φ generalizing s with
  | ofFO _ => exact Iff.rfl
  | rel _ _ => exact Iff.rfl
  | neg _ ih => exact ih (!s)
  | conj _ _ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | ex _ ih => exact ih s
  | op _ _ _ ih => exact and_congr Iff.rfl (ih ⟨0, Nat.one_pos⟩ true)

/-- On `Fin n` with `2 ≤ n`, `succToOrdered` preserves truth under every closure interpretation
(in particular both `TC.interpretation` and `DTC.interpretation`). -/
theorem realize_succToOrdered {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (I : Operator.Interpretation TC.shape (Fin n)) {Γ : List ℕ} {α : Type w}
    (φ : Operator.Formula (succLanguage L) TC.shape Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (succToOrdered φ).Realize I ρ v ↔ φ.Realize I ρ v := by
  induction φ with
  | ofFO φ =>
    simp only [succToOrdered, Operator.Formula.realize_ofFO, Ordered.realize_elimSucc_formula]
    exact LHom.realize_onFormula _ φ
  | rel r args =>
    simp only [succToOrdered, Operator.Formula.realize_rel, realize_succTermToOrdered]
  | neg _ ih => exact not_congr (ih ρ v)
  | conj _ _ ihφ ihψ => exact and_congr (ihφ ρ v) (ihψ ρ v)
  | ex _ ih => exact exists_congr fun _ => ih ρ _
  | op k body args ih =>
    refine iff_of_eq (congrArg₂ (I k) ?_ ?_)
    · funext i δ xs
      exact propext (ih i (δ.append ρ) _)
    · funext i
      exact realize_succTermToOrdered (args i) v

end Successor

end Cslib.Logic.FO.Ordered.BitElimination
