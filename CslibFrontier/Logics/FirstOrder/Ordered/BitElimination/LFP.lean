/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
public import CslibFrontier.Logics.FirstOrder.Ordered.BitReachability
public import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint
import CslibFrontier.Logics.FirstOrder.Operator.Quantifiers
import CslibFrontier.Logics.FirstOrder.Operator.Relabel
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Eliminating built-in BIT and numeric constants from FO(LFP) over linear order

The canonical ordered vocabulary `Ordered.language L` adjoins `≤`, `BIT`, and the constants `0`,
`1`, and `max` to an input language `L`. On finite structures `Fin n` with `2 ≤ n`, every checked
`FO(LFP)` formula over `Ordered.language L` translates to an equivalent checked `FO(LFP)` formula
over the order-only vocabulary `Ordered.orderLanguage L`, which adjoins only the binary weak order
`≤` (no `BIT` and no built-in constants `0`, `1`, `max`).

Over `≤` alone, `0`, non-wrapping successor `succ`, `1`, and `max` are all first-order definable.
Building directly on the three-register transition relation `Ordered.BitReachability.Step` and
`Ordered.BitReachability.reaches_iff_testBit` (introduced in PR #23642), backward reachability to
a terminal triple `(b, 0, p)` is expressed as a checked 3-ary positive least fixed point
`reachFormula b` over `orderSymbols`. Instantiating it at `(x, i, 0)` yields a checked positive
`FO(LFP)` formula `bitFormula L b x i` defining both `BIT(x, i)` (`b = true`) and `¬BIT(x, i)`
(`b = false`) over `orderLanguage L` with no free relation variables.

Replacing every `BIT` atom by `bitFormula L true` inside an arbitrary `FO(LFP)` formula introduces
no free relation variables, so syntactic positivity is preserved identically at every enclosing
fixed-point binder. The three numeric constants `0`, `1`, and `max` are eliminated uniformly across
all terms (inside first-order subformulas, relation-variable applications, and LFP argument tuples)
by quantifying three outer witnesses constrained by their unique `≤`-definitions.

## Main definitions

* `Cslib.Logic.FO.Ordered.OrderRelation`, `Cslib.Logic.FO.Ordered.orderSymbols`,
  `Cslib.Logic.FO.Ordered.orderStructure`, `Cslib.Logic.FO.Ordered.orderLanguage`: the order-only
  vocabulary adjoining only `≤` to `L` and its canonical interpretation on `Fin n`.
* `Cslib.Logic.FO.Ordered.orderLe`, `Cslib.Logic.FO.Ordered.orderInclusion`: the weak-order atom
  and the language inclusion into `Ordered.language L`.
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.reachFormula`: checked 3-ary positive `FO(LFP)`
  backward reachability for `BitReachability.Step` over `orderSymbols`.
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.bitFormula`: checked positive `FO(LFP)` definition of
  `BIT(x, i) = b` over `orderLanguage L`.
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.elimBitFOFormula`: translation of ordered first-order
  formulas from `Ordered.language L` into checked `FO(LFP)` over `Ordered.orderLanguage L`.
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.elimBitFormula`: whole-formula translation of checked
  `FO(LFP)` formulas from `Ordered.language L` to `Ordered.orderLanguage L`.

## Main results

* `Cslib.Logic.FO.Ordered.realize_orderLe`: weak-order semantics in `orderLanguage L`.
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.realize_reachFormula`: exact agreement of
  `reachFormula b` with `Relation.ReflTransGen BitReachability.Step` on `Fin n` (`2 ≤ n`).
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.realize_bitFormula`: `bitFormula L b x i` defines
  `Nat.testBit` for both Boolean answers `b` on `Fin n` (`2 ≤ n`).
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.realize_elimBitFOFormula`: semantic preservation of
  `elimBitFOFormula` on every `Fin n` with `2 ≤ n`.
* `Cslib.Logic.FO.Ordered.BitElimination.LFP.realize_elimBitFormula`: semantic preservation of
  `elimBitFormula` on every `Fin n` with `2 ≤ n` for arbitrary relation and variable environments.

## References

* [N. Immerman, *Relational Queries Computable in Polynomial Time*][Immerman1986], Theorem 1.
* [N. Immerman, *Languages That Capture Complexity Classes*][Immerman1987], Lemma 3.2 (background
  on defining `BIT` from successor by reachability; this module builds directly on the
  three-coordinate transition relation in `CslibFrontier.Logics.FirstOrder.Ordered.BitReachability`
  from PR #23642).
-/

public section

open FirstOrder Language Structure

namespace Cslib.Logic.FO.Ordered

/-! ### The order-only vocabulary `(L, ≤)` -/

/-- The weak linear order relation symbol `≤`. -/
inductive OrderRelation : ℕ → Type
  /-- Weak natural order `x ≤ y`. -/
  | le : OrderRelation 2
  deriving DecidableEq

/-- The purely relational vocabulary containing only the binary weak order `≤`. -/
abbrev orderSymbols : Language where
  Functions _ := Empty
  Relations := OrderRelation

/-- `orderSymbols` has no function symbols. -/
instance : orderSymbols.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Canonical weak linear order on `Fin n`: `le x y` holds when `x ≤ y`. -/
@[instance_reducible]
instance orderStructure {n : ℕ} : orderSymbols.Structure (Fin n) where
  RelMap r x := match r with
    | .le => x 0 ≤ x 1

/-- An input vocabulary extended by the weak linear order `≤` alone (without `BIT` or built-in
constants `0`, `1`, `max`). -/
abbrev orderLanguage (L : Language) : Language := L.sum orderSymbols

/-- Weak linear order atom applied to arbitrary terms of `orderLanguage L`. -/
@[expose] def orderLe (L : Language) {α : Type*} (s t : (orderLanguage L).Term α) :
    (orderLanguage L).Formula α :=
  Relations.formula₂ ((LHom.sumInr : orderSymbols →ᴸ orderLanguage L).onRelation .le) s t

/-- `orderLe L s t` holds under `v` on `Fin n` if and only if `s.realize v ≤ t.realize v`. -/
@[fo_realize] theorem realize_orderLe {L : Language} {α : Type*} {n : ℕ}
    [L.Structure (Fin n)] (s t : (orderLanguage L).Term α) (v : α → Fin n) :
    (orderLe L s t).Realize v ↔ s.realize v ≤ t.realize v := by
  rw [orderLe, Formula.realize_rel₂]
  rfl

/-- Inclusion of the order-only vocabulary `orderLanguage L` into the full canonical ordered
vocabulary `language L`. -/
@[expose] def orderInclusion (L : Language) : orderLanguage L →ᴸ language L where
  onFunction {_} f := match f with
    | .inl f => .inl f
    | .inr f => Empty.elim f
  onRelation {_} r := match r with
    | .inl R => .inl R
    | .inr .le => .inr .le

/-- On `Fin n` with `2 ≤ n`, the canonical ordered structure is an expansion along
`orderInclusion L`. -/
instance orderInclusion_isExpansionOn {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)] :
    (orderInclusion L).IsExpansionOn (Fin n) where
  map_onFunction {_} f _ := match f with
    | .inl _ => rfl
    | .inr f => Empty.elim f
  map_onRelation {m} r _ := match m, r with
    | _, .inl _ => rfl
    | _, .inr .le => rfl

/-! ### Checked positive LFP reachability for `BitReachability.Step` and BIT elimination -/

namespace BitElimination.LFP

open Relation

private def leVar {α : Type} (u w : α) : orderSymbols.Formula α :=
  FO.rel₂ OrderRelation.le u w

private noncomputable def isZeroF {α : Type} (x : α) : orderSymbols.Formula α :=
  Formula.iAlls Unit (leVar (.inl x) (.inr ()))

private noncomputable def isMaxF {α : Type} (x : α) : orderSymbols.Formula α :=
  Formula.iAlls Unit (leVar (.inr ()) (.inl x))

private noncomputable def succF : orderSymbols.Formula (Fin 2) :=
  ∼(leVar 1 0) ⊓ Formula.iAlls Unit (∼(leVar (.inr ()) (.inl 0)) ⟹ leVar (.inl 1) (.inr ()))

private noncomputable def isOneF {α : Type} (x : α) : orderSymbols.Formula α :=
  Formula.iExs Unit (isZeroF (.inr ()) ⊓ succF.relabel ![.inr (), .inl x])

private noncomputable def twiceF : orderSymbols.Formula (Fin 2) :=
  Formula.iExs Unit (succF.relabel ![.inl 0, .inr ()] ⊓ succF.relabel ![.inr (), .inl 1])

private noncomputable def stepFormula : orderSymbols.Formula (Fin 3 ⊕ Fin 3) :=
  (twiceF.relabel ![.inr 0, .inl 0] ⊓
    (FO.varEq (.inr 1) (.inl 1) ⊓ succF.relabel ![.inl 2, .inr 2])) ⊔
  ((isZeroF (.inl 0) ⊔ isOneF (.inl 0)) ⊓
    (FO.varEq (.inr 0) (.inl 2) ⊓
      (succF.relabel ![.inr 1, .inl 1] ⊓ isZeroF (.inr 2))))

private theorem realize_leVar {α : Type} {n : ℕ} (u w : α) (v : α → Fin n) :
    (leVar u w).Realize v ↔ v u ≤ v w := by
  rw [leVar, FO.realize_rel₂]
  rfl

private theorem realize_isZeroF {α : Type} {n : ℕ} (x : α) (v : α → Fin n) :
    (isZeroF x).Realize v ↔ (v x).val = 0 := by
  fo_simp [isZeroF, realize_leVar]
  constructor
  · intro h
    have hz := h (fun _ => ⟨0, Nat.zero_lt_of_lt (v x).isLt⟩)
    change (v x).val ≤ 0 at hz
    omega
  · intro hx y
    change (v x).val ≤ (y ()).val
    omega

private theorem realize_isMaxF {α : Type} {n : ℕ} (x : α) (v : α → Fin n) :
    (isMaxF x).Realize v ↔ (v x).val = n - 1 := by
  fo_simp [isMaxF, realize_leVar]
  have hlt := (v x).isLt
  constructor
  · intro h
    have hm := h (fun _ => ⟨n - 1, by omega⟩)
    change n - 1 ≤ (v x).val at hm
    omega
  · intro hx y
    have hy := (y ()).isLt
    change (y ()).val ≤ (v x).val
    omega

private theorem realize_succF {n : ℕ} (v : Fin 2 → Fin n) :
    succF.Realize v ↔ (v 1).val = (v 0).val + 1 := by
  fo_simp [succF, realize_leVar, not_le]
  constructor
  · rintro ⟨h, hi⟩
    have hlt : (v 0).val < (v 1).val := h
    have h1 := (v 1).isLt
    have hc := hi (fun _ => ⟨(v 0).val + 1, by omega⟩) (by
      change (v 0).val < (v 0).val + 1
      omega)
    change (v 1).val ≤ (v 0).val + 1 at hc
    omega
  · intro h
    refine ⟨?_, fun z hz => ?_⟩
    · change (v 0).val < (v 1).val
      omega
    · change (v 0).val < (z ()).val at hz
      change (v 1).val ≤ (z ()).val
      omega

private theorem realize_isOneF {α : Type} {n : ℕ} (x : α) (v : α → Fin n) :
    (isOneF x).Realize v ↔ (v x).val = 1 := by
  fo_simp [isOneF, realize_isZeroF, realize_succF]
  constructor
  · rintro ⟨z, hz, hs⟩
    omega
  · intro hx
    refine ⟨fun _ => ⟨0, Nat.zero_lt_of_lt (v x).isLt⟩, rfl, ?_⟩
    change (v x).val = 0 + 1
    omega

private theorem realize_twiceF {n : ℕ} (v : Fin 2 → Fin n) :
    twiceF.Realize v ↔ (v 1).val = (v 0).val + 2 := by
  fo_simp [twiceF, realize_succF]
  constructor
  · rintro ⟨m, h1, h2⟩
    omega
  · intro h
    have hlt := (v 1).isLt
    refine ⟨fun _ => ⟨(v 0).val + 1, by omega⟩, rfl, ?_⟩
    change (v 1).val = (v 0).val + 1 + 1
    omega

private theorem realize_stepFormula {n : ℕ} (s t : Fin 3 → Fin n) :
    stepFormula.Realize (Sum.elim s t) ↔ BitReachability.Step s t := by
  fo_simp [stepFormula, realize_twiceF, realize_succF, realize_isZeroF, realize_isOneF,
    BitReachability.Step]
  refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
  omega

private noncomputable def reachBody (b : Bool) :
    LFP.RawFormula orderSymbols [3] (Fin 3 ⊕ Fin 3) :=
  Operator.Formula.disj
    (.ofFO ((if b then isOneF (.inr 0) else isZeroF (.inr 0)) ⊓ isZeroF (.inr 1)))
    ((Operator.Formula.conj
      (.ofFO (stepFormula.relabel (Sum.elim (fun i => .inl (.inr i)) .inr)))
      (.rel .here (fun i => .var (.inr i)))).exs 3)

private theorem positive_reachBody (b : Bool) : LFP.Positive (reachBody b) := by
  change (true && ((Operator.Formula.conj _ _).exs 3).checkPolarity LFP.policy.variance true
    LFP.headMark) = true
  rw [Operator.Formula.checkPolarity_exs]
  rfl

private theorem wellFormed_reachBody (b : Bool) :
    (reachBody b).wellFormed LFP.policy = true := by
  change (true && ((Operator.Formula.conj _ _).exs 3).wellFormed LFP.policy) = true
  rw [Operator.Formula.wellFormed_exs]
  rfl

/-- Checked 3-ary positive `FO(LFP)` formula over `orderSymbols` (using only `≤`) defining backward
reachability along `BitReachability.Step` to a terminal triple `(b, 0, p)`. -/
noncomputable def reachFormula (b : Bool) : LFP.Formula orderSymbols [] (Fin 3) :=
  ⟨LFP.lfp (reachBody b) (fun i => .var i),
    (LFP.wellFormed_lfp _ _).2 ⟨wellFormed_reachBody b, positive_reachBody b⟩⟩

private theorem realize_reachBody {n : ℕ} (b : Bool) (v : Fin 3 → Fin n)
    (R : Set (Fin 3 → Fin n)) (xs : Fin 3 → Fin n) :
    (reachBody b).Realize LFP.interpretation (ScopedEnv.cons R ScopedEnv.empty) (Sum.elim v xs) ↔
      ((xs 0).val = b.toNat ∧ (xs 1).val = 0) ∨ ∃ t, BitReachability.Step xs t ∧ t ∈ R := by
  have hterm :
      ((if b then isOneF (.inr 0) else isZeroF (.inr 0)) ⊓ isZeroF (.inr 1)).Realize
        (Sum.elim v xs) ↔ (xs 0).val = b.toNat ∧ (xs 1).val = 0 := by
    cases b <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Formula.realize_inf,
        realize_isZeroF, realize_isOneF, Sum.elim_inr, Bool.toNat_false, Bool.toNat_true]
  have hstep (t : Fin 3 → Fin n) :
      (stepFormula.relabel (Sum.elim (fun i => .inl (.inr i)) .inr)).Realize
        (Sum.elim (Sum.elim v xs) t) ↔ BitReachability.Step xs t := by
    rw [Formula.realize_relabel]
    have hcomp : Sum.elim (Sum.elim v xs) t ∘ Sum.elim (fun i => .inl (.inr i)) .inr =
        Sum.elim xs t := by
      funext x
      cases x <;> rfl
    rw [hcomp]
    exact realize_stepFormula xs t
  simp only [reachBody, Operator.Formula.realize_disj, Operator.Formula.realize_ofFO,
    Operator.Formula.realize_exs, Operator.Formula.realize_conj, Operator.Formula.realize_rel,
    ScopedEnv.cons_here, Term.realize_var, Sum.elim_inr, hterm, hstep]

/-- On `Fin n` with `2 ≤ n`, `reachFormula b` holds at `v` exactly when `v` reaches some terminal
triple `(b, 0, p)` under `BitReachability.Step`. -/
theorem realize_reachFormula {n : ℕ} [Fact (2 ≤ n)] (b : Bool) (v : Fin 3 → Fin n) :
    (reachFormula b).Realize ScopedEnv.empty v ↔
      ∃ p : Fin n, ReflTransGen BitReachability.Step v
        ![⟨b.toNat, b.toNat_lt.trans_le Fact.out⟩,
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two Fact.out⟩, p] := by
  let bFin : Fin n := ⟨b.toNat, b.toNat_lt.trans_le Fact.out⟩
  let zFin : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two Fact.out⟩
  let F := LFP.stepHom (reachBody b) (positive_reachBody b) ScopedEnv.empty v
  let T : Set (Fin 3 → Fin n) :=
    {s | ∃ p : Fin n, ReflTransGen BitReachability.Step s ![bFin, zFin, p]}
  have hlfp : F.lfp = T := by
    refine Set.Subset.antisymm (F.lfp_le fun s hs => ?_) (fun s ⟨p, hp⟩ => ?_)
    · rw [show s ∈ F T ↔ _ from realize_reachBody b v T s] at hs
      rcases hs with ⟨h0, h1⟩ | ⟨t, hst, p, htp⟩
      · refine ⟨s 2, ?_⟩
        have hs' : s = ![bFin, zFin, s 2] := by
          funext i
          match i with
          | 0 => exact Fin.ext h0
          | 1 => exact Fin.ext h1
          | 2 => rfl
        exact hs' ▸ .refl
      · exact ⟨p, htp.head hst⟩
    · refine hp.head_induction_on ?_ fun hst _ ih => ?_
      · rw [← F.map_lfp]
        exact (realize_reachBody b v F.lfp ![bFin, zFin, p]).2 (Or.inl ⟨rfl, rfl⟩)
      · rw [← F.map_lfp]
        exact (realize_reachBody b v F.lfp _).2 (Or.inr ⟨_, hst, ih⟩)
  change (LFP.lfp (reachBody b) (fun i => .var i)).Realize LFP.interpretation ScopedEnv.empty v ↔ _
  rw [LFP.realize_lfp (reachBody b) (positive_reachBody b)]
  change v ∈ F.lfp ↔ v ∈ T
  rw [hlfp]

/-- Checked positive `FO(LFP)` formula over `orderLanguage L` (`≤` alone, no `BIT` or built-in
constants) that tests whether bit `i` of `x` equals `b`. Works for both `b = true` (`BIT(x, i)`)
and `b = false` (`¬BIT(x, i)`), and contains no free relation variables. -/
noncomputable def bitFormula (L : Language) {α : Type} (b : Bool)
    (x i : (orderLanguage L).Term α) : LFP.Formula (orderLanguage L) [] α :=
  ⟨(Operator.Formula.conj
    (.ofFO (Term.equal (.var (.inr 0)) (x.relabel Sum.inl) ⊓
      (Term.equal (.var (.inr 1)) (i.relabel Sum.inl) ⊓
        (LHom.sumInr : orderSymbols →ᴸ orderLanguage L).onFormula (isZeroF (.inr 2)))))
    (((reachFormula b).val.mapLHom LHom.sumInr).relabel Sum.inr)).exs 3,
  by
    rw [Operator.Formula.wellFormed_exs]
    change (true && (((reachFormula b).val.mapLHom LHom.sumInr).relabel Sum.inr).wellFormed
      LFP.policy) = true
    rw [Operator.Formula.wellFormed_relabel, Operator.Formula.wellFormed_mapLHom,
      (reachFormula b).property]
    rfl⟩

/-- On `Fin n` with `2 ≤ n`, `bitFormula L b x i` holds exactly when bit `i` of `x` equals `b`. -/
theorem realize_bitFormula {L : Language} {α : Type} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (b : Bool) (x i : (orderLanguage L).Term α) (v : α → Fin n) :
    (bitFormula L b x i).Realize ScopedEnv.empty v ↔
      (x.realize v).val.testBit (i.realize v).val = b := by
  have hn : 2 ≤ n := Fact.out
  let _ : NeZero n := ⟨by omega⟩
  simp only [bitFormula, LFP.Formula.Realize, Operator.Formula.realize_exs,
    Operator.Formula.realize_conj, Operator.Formula.realize_ofFO, Formula.realize_inf,
    Formula.realize_equal, Term.realize_var, Term.realize_relabel, LHom.realize_onFormula,
    realize_isZeroF, Operator.Formula.realize_relabel, Operator.Formula.realize_mapLHom,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr]
  have hiff (xs : Fin 3 → Fin n) :
      (xs 0 = x.realize v ∧ xs 1 = i.realize v ∧ (xs 2).val = 0) ↔
        xs = ![x.realize v, i.realize v, 0] := by
    constructor
    · rintro ⟨h0, h1, h2⟩
      funext j
      match j with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact Fin.ext h2
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
  simp_rw [hiff, exists_eq_left]
  rw [show ((reachFormula b).val.Realize LFP.interpretation ScopedEnv.empty
      ![x.realize v, i.realize v, 0]) ↔ _ from realize_reachFormula b _]
  change (∃ p : Fin n, ReflTransGen BitReachability.Step ![x.realize v, i.realize v, 0]
    ![⟨b.toNat, b.toNat_lt.trans_le hn⟩, 0, p]) ↔ _
  rw [BitReachability.reaches_iff_testBit _ _ _ b.toNat_lt]
  cases ((x.realize v).val.testBit (i.realize v).val) <;> cases b <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_ne_one, Nat.one_ne_zero,
      Bool.false_eq_true, Bool.true_eq_false]

/-! ### Whole-formula elimination of `BIT` and numeric constants `0`, `1`, `max` -/

private def finOfConst : NumericFunction 0 → Fin 3
  | .zero => 0
  | .one => 1
  | .max => 2

private def constVal (n : ℕ) [Fact (2 ≤ n)] (c : NumericFunction 0) : Fin n :=
  ⟨c.index n, c.index_lt Fact.out⟩

private def emptyRelVar {Γ : List ℕ} {k : ℕ} (r : Operator.RelVar [] k) : Operator.RelVar Γ k :=
  nomatch r

private def elimConstTerm {L : Language} {α : Type} : (language L).Term α →
    (orderLanguage L).Term (NumericFunction 0 ⊕ α)
  | .var a => .var (.inr a)
  | .func (.inl f) ts =>
      .func ((LHom.sumInl : L →ᴸ orderLanguage L).onFunction f) (fun i => elimConstTerm (ts i))
  | .func (.inr .zero) _ => .var (.inl .zero)
  | .func (.inr .one) _ => .var (.inl .one)
  | .func (.inr .max) _ => .var (.inl .max)

private theorem realize_elimConstTerm {L : Language} {α : Type} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (t : (language L).Term α) (v : α → Fin n) :
    (elimConstTerm t).realize (Sum.elim (constVal n) v) = t.realize v := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | inl f =>
      change Structure.funMap (L := L) f (fun i => (elimConstTerm (ts i)).realize _) =
        Structure.funMap (L := L) f (fun i => (ts i).realize v)
      congr 1
      funext i
      exact ih i
    | inr c =>
      cases c <;> rfl

private def snocMap {α : Type} {k : ℕ} :
    NumericFunction 0 ⊕ (α ⊕ Fin (k + 1)) → Option (NumericFunction 0 ⊕ (α ⊕ Fin k))
  | .inl c => some (.inl c)
  | .inr (.inl a) => some (.inr (.inl a))
  | .inr (.inr i) => Fin.lastCases none (fun j => some (.inr (.inr j))) i

private theorem snocMap_comp {α : Type} {n k : ℕ} [Fact (2 ≤ n)] (v : α → Fin n)
    (xs : Fin k → Fin n) (x : Fin n) :
    (fun o => Option.elim o x (Sum.elim (constVal n) (Sum.elim v xs))) ∘ snocMap =
      Sum.elim (constVal n) (Sum.elim v (Fin.snoc xs x)) := by
  funext y
  rcases y with c | a | i
  · rfl
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, snocMap, Fin.lastCases_last, Option.elim_none, Fin.snoc_last,
        Sum.elim_inr]
    · simp only [Function.comp_apply, snocMap, Fin.lastCases_castSucc, Option.elim_some,
        Fin.snoc_castSucc, Sum.elim_inr]

private noncomputable def elimBitFO {L : Language} {α : Type} :
    {k : ℕ} → (language L).BoundedFormula α k →
      LFP.RawFormula (orderLanguage L) [] (NumericFunction 0 ⊕ (α ⊕ Fin k))
  | _, .falsum => .ofFO ⊥
  | _, .equal s t => .ofFO (Term.equal (elimConstTerm s) (elimConstTerm t))
  | _, .rel (.inl R) ts =>
      .ofFO (Relations.formula ((LHom.sumInl : L →ᴸ orderLanguage L).onRelation R)
        (fun i => elimConstTerm (ts i)))
  | _, .rel (.inr .le) ts =>
      .ofFO (orderLe L (elimConstTerm (ts 0)) (elimConstTerm (ts 1)))
  | _, .rel (.inr .bit) ts =>
      (bitFormula L true (elimConstTerm (ts 0)) (elimConstTerm (ts 1))).val
  | _, .imp φ ψ => .neg (.conj (elimBitFO φ) (.neg (elimBitFO ψ)))
  | _, .all φ => Operator.Formula.all ((elimBitFO φ).relabel snocMap)

private theorem wellFormed_elimBitFO {L : Language} {α : Type} {k : ℕ}
    (φ : (language L).BoundedFormula α k) :
    (elimBitFO φ).wellFormed LFP.policy = true := by
  induction φ with
  | falsum => rfl
  | equal _ _ => rfl
  | rel R _ =>
    rcases R with _ | (_ | _)
    · rfl
    · rfl
    · exact (bitFormula L true _ _).property
  | imp _ _ ihφ ihψ =>
    change ((elimBitFO _).wellFormed LFP.policy && (elimBitFO _).wellFormed LFP.policy) = true
    rw [ihφ, ihψ]
    rfl
  | all _ ih =>
    change ((elimBitFO _).relabel snocMap).wellFormed LFP.policy = true
    rw [Operator.Formula.wellFormed_relabel, ih]

private theorem realize_elimBitFO {L : Language} {α : Type} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {k : ℕ} (φ : (language L).BoundedFormula α k)
    (v : α → Fin n) (xs : Fin k → Fin n) :
    (elimBitFO φ).Realize LFP.interpretation ScopedEnv.empty
        (Sum.elim (constVal n) (Sum.elim v xs)) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact Formula.realize_bot
  | equal s t =>
    rw [elimBitFO, Operator.Formula.realize_ofFO, Formula.realize_equal,
      realize_elimConstTerm, realize_elimConstTerm]
    rfl
  | rel R ts =>
    rcases R with R | (_ | _)
    · rw [elimBitFO, Operator.Formula.realize_ofFO, Formula.realize_rel]
      simp only [realize_elimConstTerm]
      rfl
    · rw [elimBitFO, Operator.Formula.realize_ofFO, realize_orderLe,
        realize_elimConstTerm, realize_elimConstTerm]
      rfl
    · rw [elimBitFO]
      have hb := realize_bitFormula (L := L) true (elimConstTerm (ts 0)) (elimConstTerm (ts 1))
        (Sum.elim (constVal n) (Sum.elim v xs))
      rw [realize_elimConstTerm, realize_elimConstTerm] at hb
      exact hb
  | imp _ _ ihφ ihψ =>
    simp only [elimBitFO, Operator.Formula.realize_neg, Operator.Formula.realize_conj,
      ihφ xs, ihψ xs, BoundedFormula.realize_imp, not_and, not_not]
  | all _ ih =>
    simp only [elimBitFO, Operator.Formula.realize_all, Operator.Formula.realize_relabel,
      BoundedFormula.realize_all]
    refine forall_congr' fun x => ?_
    rw [snocMap_comp, ih (Fin.snoc xs x)]

private noncomputable def bindConsts {L : Language} {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula (orderLanguage L) Γ (NumericFunction 0 ⊕ α)) :
    LFP.RawFormula (orderLanguage L) Γ α :=
  (Operator.Formula.conj
    (.ofFO ((LHom.sumInr : orderSymbols →ᴸ orderLanguage L).onFormula
      (isZeroF (.inr 0) ⊓ (isOneF (.inr 1) ⊓ isMaxF (.inr 2)))))
    (φ.relabel (Sum.elim (fun c => .inr (finOfConst c)) .inl))).exs 3

private theorem wellFormed_bindConsts {L : Language} {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula (orderLanguage L) Γ (NumericFunction 0 ⊕ α)) :
    (bindConsts φ).wellFormed LFP.policy = φ.wellFormed LFP.policy := by
  rw [bindConsts, Operator.Formula.wellFormed_exs]
  change (true && (φ.relabel _).wellFormed LFP.policy) = φ.wellFormed LFP.policy
  rw [Operator.Formula.wellFormed_relabel, Bool.true_and]

private theorem realize_bindConsts {L : Language} {Γ : List ℕ} {α : Type} {n : ℕ}
    [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (φ : LFP.RawFormula (orderLanguage L) Γ (NumericFunction 0 ⊕ α))
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (bindConsts φ).Realize LFP.interpretation ρ v ↔
      φ.Realize LFP.interpretation ρ (Sum.elim (constVal n) v) := by
  let cTuple : Fin 3 → Fin n := ![constVal n .zero, constVal n .one, constVal n .max]
  simp only [bindConsts, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
    Operator.Formula.realize_ofFO, LHom.realize_onFormula, Formula.realize_inf,
    realize_isZeroF, realize_isOneF, realize_isMaxF, Operator.Formula.realize_relabel, Sum.elim_inr]
  have hguard (xs : Fin 3 → Fin n) :
      ((xs 0).val = 0 ∧ (xs 1).val = 1 ∧ (xs 2).val = n - 1) ↔ xs = cTuple := by
    constructor
    · rintro ⟨h0, h1, h2⟩
      funext j
      match j with
      | 0 => exact Fin.ext h0
      | 1 => exact Fin.ext h1
      | 2 => exact Fin.ext h2
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
  simp_rw [hguard, exists_eq_left]
  have hcomp : Sum.elim v cTuple ∘ Sum.elim (fun c => .inr (finOfConst c)) .inl =
      Sum.elim (constVal n) v := by
    funext y
    rcases y with c | a
    · cases c <;> rfl
    · rfl
  rw [hcomp]

/-- Translate any first-order formula over the full ordered vocabulary `Ordered.language L` (with
`≤`, `BIT`, `0`, `1`, `max`) into an equivalent checked positive `FO(LFP)` formula over the
order-only vocabulary `Ordered.orderLanguage L` (`≤` alone). -/
noncomputable def elimBitFOFormula {L : Language} {α : Type}
    (φ : (language L).Formula α) : LFP.Formula (orderLanguage L) [] α :=
  ⟨bindConsts ((elimBitFO φ).relabel (Sum.map id (Sum.elim id Fin.elim0))), by
    rw [wellFormed_bindConsts, Operator.Formula.wellFormed_relabel, wellFormed_elimBitFO]⟩

/-- **Semantic preservation of `elimBitFOFormula`:** on every canonical ordered structure `Fin n`
with `2 ≤ n`, translating an ordered first-order formula to order-only `FO(LFP)` preserves truth. -/
theorem realize_elimBitFOFormula {L : Language} {α : Type} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (φ : (language L).Formula α) (v : α → Fin n) :
    (elimBitFOFormula φ).Realize ScopedEnv.empty v ↔ φ.Realize v := by
  rw [elimBitFOFormula, LFP.Formula.Realize, realize_bindConsts, Operator.Formula.realize_relabel]
  have hcomp : Sum.elim (constVal n) v ∘ Sum.map id (Sum.elim id Fin.elim0) =
      Sum.elim (constVal n) (Sum.elim v default) := by
    funext y
    rcases y with c | a | i
    · rfl
    · rfl
    · exact i.elim0
  rw [hcomp]
  exact realize_elimBitFO φ v default

private noncomputable def elimBitWithConsts {L : Language} :
    {Γ : List ℕ} → {α : Type} → LFP.RawFormula (language L) Γ α →
      LFP.RawFormula (orderLanguage L) Γ (NumericFunction 0 ⊕ α)
  | _, _, .ofFO φ =>
      ((elimBitFO φ).relabel (Sum.map id (Sum.elim id Fin.elim0))).relabelRel emptyRelVar
  | _, _, .rel r args => .rel r (fun i => elimConstTerm (args i))
  | _, _, .neg φ => .neg (elimBitWithConsts φ)
  | _, _, .conj φ ψ => .conj (elimBitWithConsts φ) (elimBitWithConsts ψ)
  | _, _, .ex φ =>
      .ex ((elimBitWithConsts φ).relabel (Sum.elim (fun c => some (.inl c)) (Option.map Sum.inr)))
  | _, _, .op _k body args =>
      LFP.lfp ((elimBitWithConsts (body 0)).relabel (Equiv.sumAssoc _ _ _).symm)
        (fun i => elimConstTerm (args i))

private theorem checkPolarity_elimBitWithConsts {L : Language} {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula (language L) Γ α) (sign : Bool) (mark : Operator.Marking Γ) :
    (elimBitWithConsts φ).checkPolarity LFP.policy.variance sign mark =
      φ.checkPolarity LFP.policy.variance sign mark := by
  induction φ generalizing sign with
  | ofFO φ =>
    rw [elimBitWithConsts, Operator.Formula.checkPolarity_relabelRel,
      Operator.Formula.checkPolarity_relabel]
    have hempty : (fun {k} (r : Operator.RelVar [] k) => mark (emptyRelVar r)) =
        (fun {_} _ => false) := by
      funext k r
      exact nomatch r
    rw [hempty, Operator.Formula.checkPolarity_false]
    rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih _ _
  | conj _ _ ihφ ihψ =>
    change ((elimBitWithConsts _).checkPolarity _ _ _ &&
        (elimBitWithConsts _).checkPolarity _ _ _) = _
    rw [ihφ, ihψ]
    rfl
  | ex _ ih =>
    change ((elimBitWithConsts _).relabel _).checkPolarity _ _ _ = _
    rw [Operator.Formula.checkPolarity_relabel, ih]
    rfl
  | op k body args ih =>
    change decide (∀ _ : Fin 1, ((elimBitWithConsts (body 0)).relabel _).checkPolarity
        LFP.policy.variance sign (mark.outer [k]) = true) =
      decide (∀ i : Fin 1, (body i).checkPolarity LFP.policy.variance sign (mark.outer [k]) = true)
    simp only [Fin.forall_fin_one, Operator.Formula.checkPolarity_relabel, ih]

private theorem wellFormed_elimBitWithConsts {L : Language} {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula (language L) Γ α) :
    (elimBitWithConsts φ).wellFormed LFP.policy = φ.wellFormed LFP.policy := by
  induction φ with
  | ofFO φ =>
    rw [elimBitWithConsts, Operator.Formula.wellFormed_relabelRel,
      Operator.Formula.wellFormed_relabel, wellFormed_elimBitFO]
    rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih
  | conj _ _ ihφ ihψ =>
    change ((elimBitWithConsts _).wellFormed _ && (elimBitWithConsts _).wellFormed _) = _
    rw [ihφ, ihψ]
    rfl
  | ex _ ih =>
    change ((elimBitWithConsts _).relabel _).wellFormed _ = _
    rw [Operator.Formula.wellFormed_relabel, ih]
    rfl
  | op k body args ih =>
    have hop : Operator.Formula.op k body args = LFP.lfp (body 0) args := by
      unfold LFP.lfp
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
    rw [elimBitWithConsts, hop]
    apply Bool.eq_iff_iff.mpr
    simp only [LFP.wellFormed_lfp, Operator.Formula.wellFormed_relabel, LFP.Positive,
      Operator.Formula.checkPolarity_relabel, checkPolarity_elimBitWithConsts, ih]

private theorem realize_elimBitWithConsts {L : Language} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {Γ : List ℕ} {α : Type} (φ : LFP.RawFormula (language L) Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimBitWithConsts φ).Realize LFP.interpretation ρ (Sum.elim (constVal n) v) ↔
      φ.Realize LFP.interpretation ρ v := by
  induction φ with
  | ofFO φ =>
    rw [elimBitWithConsts, Operator.Formula.realize_relabelRel, Operator.Formula.realize_relabel]
    have hρ : (⟨fun r => ρ (emptyRelVar r)⟩ : Operator.RelEnv [] (Fin n)) = ScopedEnv.empty := by
      ext k r
      exact nomatch r
    have hcomp : Sum.elim (constVal n) v ∘ Sum.map id (Sum.elim id Fin.elim0) =
        Sum.elim (constVal n) (Sum.elim v default) := by
      funext y
      rcases y with c | a | i
      · rfl
      · rfl
      · exact i.elim0
    change (elimBitFO φ).Realize LFP.interpretation ⟨fun r => ρ (emptyRelVar r)⟩
        (Sum.elim (constVal n) v ∘ Sum.map id (Sum.elim id Fin.elim0)) ↔ _
    rw [hρ, hcomp]
    exact realize_elimBitFO φ v default
  | rel r args =>
    simp only [elimBitWithConsts, Operator.Formula.realize_rel, realize_elimConstTerm]
  | neg _ ih => exact not_congr (ih ρ v)
  | conj _ _ ihφ ihψ => exact and_congr (ihφ ρ v) (ihψ ρ v)
  | ex _ ih =>
    simp only [elimBitWithConsts, Operator.Formula.realize_ex, Operator.Formula.realize_relabel]
    refine exists_congr fun x => ?_
    have hcomp :
        (fun y => Option.elim (Sum.elim (fun c => some (.inl c)) (Option.map Sum.inr) y) x
          (Sum.elim (constVal n) v)) = Sum.elim (constVal n) (Option.elim · x v) := by
      funext y
      rcases y with c | (_ | a) <;> rfl
    exact (iff_of_eq (congrArg _ hcomp)).trans (ih ρ (Option.elim · x v))
  | op k body args ih =>
    change (fun i => (elimConstTerm (args i)).realize (Sum.elim (constVal n) v)) ∈
        sInf {R : Set (Fin k → Fin n) | ∀ ys,
          ((elimBitWithConsts (body 0)).relabel (Equiv.sumAssoc _ _ _).symm).Realize
            LFP.interpretation
            ((ScopedEnv.cons (D := fun m => Set (Fin m → Fin n)) R ScopedEnv.empty).append ρ)
            (Sum.elim (Sum.elim (constVal n) v) ys) → ys ∈ R} ↔
      (fun i => (args i).realize v) ∈
        sInf {R : Set (Fin k → Fin n) | ∀ ys,
          (body 0).Realize LFP.interpretation
            ((ScopedEnv.cons (D := fun m => Set (Fin m → Fin n)) R ScopedEnv.empty).append ρ)
            (Sum.elim v ys) → ys ∈ R}
    simp only [realize_elimConstTerm, Operator.Formula.realize_relabel, ScopedEnv.append_cons,
      ScopedEnv.append_empty]
    have hcomp (ys : Fin k → Fin n) :
        Sum.elim (Sum.elim (constVal n) v) ys ∘ (Equiv.sumAssoc _ _ _).symm =
          Sum.elim (constVal n) (Sum.elim v ys) := by
      funext y
      rcases y with c | a | i <;> rfl
    simp only [hcomp, ih 0]

/-- Translate any checked `FO(LFP)` formula over the full ordered vocabulary `Ordered.language L`
(with `≤`, `BIT`, `0`, `1`, `max`) into an equivalent checked `FO(LFP)` formula over the
order-only vocabulary `Ordered.orderLanguage L` (`≤` alone), preserving relation contexts, free
variables, and syntactic positivity at every nested fixed-point binder. -/
noncomputable def elimBitFormula {L : Language} {Γ : List ℕ} {α : Type}
    (φ : LFP.Formula (language L) Γ α) : LFP.Formula (orderLanguage L) Γ α :=
  ⟨bindConsts (elimBitWithConsts φ.val), by
    rw [wellFormed_bindConsts, wellFormed_elimBitWithConsts, φ.property]⟩

/-- **Semantic preservation of `elimBitFormula`:** on every canonical ordered structure `Fin n`
with `2 ≤ n`, eliminating `BIT` and the numeric constants `0`, `1`, `max` preserves truth for
arbitrary relation valuations `ρ` and free-variable assignments `v`. -/
theorem realize_elimBitFormula {L : Language} {Γ : List ℕ} {α : Type} {n : ℕ}
    [Fact (2 ≤ n)] [L.Structure (Fin n)] (φ : LFP.Formula (language L) Γ α)
    (ρ : Operator.RelEnv Γ (Fin n)) (v : α → Fin n) :
    (elimBitFormula φ).Realize ρ v ↔ φ.Realize ρ v := by
  rw [elimBitFormula, LFP.Formula.Realize, realize_bindConsts]
  exact realize_elimBitWithConsts φ.val ρ v

end BitElimination.LFP

end Cslib.Logic.FO.Ordered
