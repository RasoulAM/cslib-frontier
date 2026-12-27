/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Demand

/-!
# Per-tag vector query budgets

Library infrastructure (no cited result) for bounding each category of external oracle query made
by a `ProbOracleComp` independently. `IsQueryBoundedBy tag B program` is defined pointwise over
`Cslib.OracleComp.IsCostBounded` via the indicator cost `tagCost tag t`, so private samples are
free and existing `IsCostBounded` lemmas apply directly.

Weighted collapse reuses `Cslib.OracleComp.IsCostBounded.sum_mul` for scalar `IsQueryBounded` and
matrix-style budget transfer across `ProbOracleComp.simulate` and `ProbOracleComp.simulateState`.
Supporting `simp` and scoped `grind` lemmas cover `tagCost`, `pure`, `sample`, `map`, single
queries, monotonicity, `sample_bind`, `bind`, and lifting a scalar `IsQueryBounded` bound.

Natural-number cost sums are left-associated (such as `B₁ t + B₂ t`) to match
`OracleComp.IsCostBounded.liftBind` and avoid right-associated `Nat.add` unification blowup. Query
budgets bound oracle interaction only, not running time.

## Main definitions

* `Cslib.ProbOracleComp.tagCost`: indicator cost charging `1` to external queries with tag `t` and
  `0` to all other queries and private samples.
* `Cslib.ProbOracleComp.IsQueryBoundedBy`: pointwise per-tag `OracleComp.IsCostBounded` budget.

## Main results

* `Cslib.ProbOracleComp.isQueryBoundedBy_query_bind_iff`: characterization of a query-prefixed
  continuation by `0 < B (tag q)` and decrementing `B` at `tag q`.
* `Cslib.ProbOracleComp.IsQueryBoundedBy.to_isCostBounded`,
  `Cslib.ProbOracleComp.IsQueryBoundedBy.to_isQueryBounded`: weighted collapse of a finite-tag
  vector budget to a scalar external cost or total query count.
* `Cslib.ProbOracleComp.IsQueryBoundedBy.simulate`,
  `Cslib.ProbOracleComp.IsQueryBoundedBy.simulateState`: matrix-style budget composition across
  stateless and stateful oracle simulation.
-/

public section

namespace Cslib.ProbOracleComp

open scoped BigOperators

universe u u' v v'

/-! ### Indicator costs -/

section TagCost

variable {Query : Type u} {Tag : Type v} [DecidableEq Tag]

/-- Indicator cost charging `1` to external queries tagged `t` and `0` to everything else. -/
@[expose] def tagCost (tag : Query → Tag) (t : Tag) : ℕ ⊕ Query → ℕ :=
  Sum.elim (fun _ => 0) (fun q => if tag q = t then 1 else 0)

/-- Private samples have zero `tagCost`. -/
@[simp, scoped grind =]
theorem tagCost_inl (tag : Query → Tag) (t : Tag) (n : ℕ) : tagCost tag t (.inl n) = 0 := rfl

/-- Conditional evaluation of `tagCost` on an external query. -/
@[scoped grind =]
theorem tagCost_inr (tag : Query → Tag) (t : Tag) (q : Query) :
    tagCost tag t (.inr q) = if tag q = t then 1 else 0 := rfl

/-- An external query costs `1` at its own tag. -/
@[simp, scoped grind =]
theorem tagCost_inr_self (tag : Query → Tag) (q : Query) : tagCost tag (tag q) (.inr q) = 1 :=
  ite_eq_left rfl

/-- An external query costs `0` at any tag distinct from its own. -/
@[simp]
theorem tagCost_inr_of_ne (tag : Query → Tag) {t : Tag} {q : Query} (h : tag q ≠ t) :
    tagCost tag t (.inr q) = 0 :=
  ite_eq_right h

/-- Every `tagCost` value is at most `1`. -/
theorem tagCost_le_one (tag : Query → Tag) (t : Tag) (q : ℕ ⊕ Query) : tagCost tag t q ≤ 1 := by
  cases q with
  | inl _ => simp
  | inr q =>
    rw [tagCost_inr]
    split_ifs <;> omega

scoped grind_pattern tagCost_le_one => tagCost tag t q

/-- Summing weighted `tagCost` indicators over all tags selects `w (tag q)`. -/
@[simp]
theorem sum_tagCost_mul_inr [Fintype Tag] (tag : Query → Tag) (w : Tag → ℕ) (q : Query) :
    ∑ t : Tag, tagCost tag t (.inr q) * w t = w (tag q) := by
  simp [tagCost_inr, ite_mul]

end TagCost

/-! ### Per-tag vector query budgets -/

/-- Per-tag external query budget: on every execution path, `program` makes at most `B t` external
queries carrying tag `t`, regardless of private samples and oracle replies. -/
@[expose] def IsQueryBoundedBy {Query : Type u} {Tag : Type v} {α : Type} [DecidableEq Tag]
    {spec : Query → Type} (tag : Query → Tag) (B : Tag → ℕ)
    (program : ProbOracleComp spec α) : Prop :=
  ∀ t : Tag, OracleComp.IsCostBounded (tagCost tag t) program (B t)

section Structural

variable {Query : Type u} {Tag : Type v} {α β : Type} [DecidableEq Tag]
  {spec : Query → Type} {tag : Query → Tag}

/-- Returning a value satisfies every vector budget. -/
@[simp, scoped grind .]
theorem isQueryBoundedBy_pure (tag : Query → Tag) (B : Tag → ℕ) (a : α) :
    IsQueryBoundedBy (spec := spec) tag B (pure a) :=
  fun t => .pure a (B t)

/-- Private sampling satisfies every vector budget. -/
@[simp, scoped grind .]
theorem isQueryBoundedBy_sample (tag : Query → Tag) (B : Tag → ℕ) (p : ProbComp α) :
    IsQueryBoundedBy (spec := spec) tag B (sample p) :=
  fun _ => (isCostBounded_sample _ p).mono (Nat.zero_le _)

/-- Deterministic postprocessing leaves a vector budget unchanged. -/
@[simp, scoped grind =]
theorem isQueryBoundedBy_map_iff (tag : Query → Tag) (B : Tag → ℕ) (f : α → β)
    (program : ProbOracleComp spec α) :
    IsQueryBoundedBy tag B (f <$> program) ↔ IsQueryBoundedBy tag B program :=
  forall_congr' fun t => OracleComp.isCostBounded_map_iff f program (B t)

/-- `query q >>= next` satisfies `B` iff `0 < B (tag q)` and every continuation satisfies `B` with
`tag q` decremented by `1`. -/
@[simp, scoped grind =]
theorem isQueryBoundedBy_query_bind_iff (tag : Query → Tag) (B : Tag → ℕ) (q : Query)
    (next : spec q → ProbOracleComp spec β) :
    IsQueryBoundedBy tag B (query q >>= next) ↔
      0 < B (tag q) ∧
        ∀ r, IsQueryBoundedBy tag (Function.update B (tag q) (B (tag q) - 1)) (next r) := by
  have hiff (t : Tag) :
      OracleComp.IsCostBounded (tagCost tag t) (query q >>= next) (B t) ↔
        tagCost tag t (.inr q) ≤ B t ∧
          ∀ r, OracleComp.IsCostBounded (tagCost tag t) (next r) (B t - tagCost tag t (.inr q)) :=
    OracleComp.IsCostBounded.liftBind_iff (q := Sum.inr q)
  constructor
  · intro h
    refine ⟨?_, fun r t => ?_⟩
    · simpa only [tagCost_inr_self, Nat.succ_le_iff] using ((hiff (tag q)).mp (h (tag q))).1
    · have ht := ((hiff t).mp (h t)).2 r
      by_cases heq : t = tag q
      · subst heq
        simpa only [tagCost_inr_self, Function.update_self] using ht
      · simpa only [tagCost_inr_of_ne tag (Ne.symm heq), Function.update_of_ne heq,
          Nat.sub_zero] using ht
  · rintro ⟨hpos, hnext⟩ t
    refine (hiff t).mpr ?_
    by_cases heq : t = tag q
    · subst heq
      refine ⟨by simpa only [tagCost_inr_self, Nat.succ_le_iff] using hpos, fun r => ?_⟩
      simpa only [tagCost_inr_self, Function.update_self] using hnext r (tag q)
    · refine ⟨by simp [Ne.symm heq], fun r => ?_⟩
      simpa only [tagCost_inr_of_ne tag (Ne.symm heq), Function.update_of_ne heq,
        Nat.sub_zero] using hnext r t

/-- A single external query `q` satisfies `B` iff `0 < B (tag q)`. -/
@[simp, scoped grind =]
theorem isQueryBoundedBy_query_iff (tag : Query → Tag) (B : Tag → ℕ) (q : Query) :
    IsQueryBoundedBy (spec := spec) tag B (query q) ↔ 0 < B (tag q) := by
  simpa only [bind_pure, isQueryBoundedBy_pure, implies_true, and_true] using
    isQueryBoundedBy_query_bind_iff (spec := spec) tag B q (fun r => pure r)

namespace IsQueryBoundedBy

/-- Pointwise monotonicity in the budget vector. -/
theorem mono {B B' : Tag → ℕ} {program : ProbOracleComp spec α}
    (h : IsQueryBoundedBy tag B program) (hle : ∀ t, B t ≤ B' t) :
    IsQueryBoundedBy tag B' program :=
  fun t => (h t).mono (hle t)

/-- Private sampling followed by a continuation preserves the continuation's vector budget. -/
theorem sample_bind {B : Tag → ℕ} {p : ProbComp α} {next : α → ProbOracleComp spec β}
    (hnext : ∀ a, IsQueryBoundedBy tag B (next a)) :
    IsQueryBoundedBy tag B (sample p >>= next) :=
  fun t => isCostBounded_sample_bind fun a => hnext a t

/-- Sequential composition adds vector budgets pointwise (left-associated). -/
theorem bind {B₁ B₂ : Tag → ℕ} {program : ProbOracleComp spec α}
    {next : α → ProbOracleComp spec β}
    (h : IsQueryBoundedBy tag B₁ program) (hnext : ∀ a, IsQueryBoundedBy tag B₂ (next a)) :
    IsQueryBoundedBy tag (fun t => B₁ t + B₂ t) (program >>= next) :=
  fun t => (h t).bind fun a => hnext a t

/-- A scalar external query bound `n` implies the constant vector budget `fun _ => n`. -/
theorem of_isQueryBounded {program : ProbOracleComp spec α} {n : ℕ}
    (h : program.IsQueryBounded n) : IsQueryBoundedBy tag (fun _ => n) program :=
  fun t => h.of_le fun q => by
    cases q with
    | inl _ => simp
    | inr q => exact tagCost_le_one tag t (.inr q)

/-- Collapse a finite-tag vector budget under weights `w` to scalar cost `∑ t, B t * w t`. -/
theorem to_isCostBounded [Fintype Tag] {B : Tag → ℕ} {program : ProbOracleComp spec α}
    (h : IsQueryBoundedBy tag B program) (w : Tag → ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun q => w (tag q)))
      program (∑ t : Tag, B t * w t) :=
  (OracleComp.IsCostBounded.sum_mul Finset.univ w (fun t _ => h t)).of_le fun q => by
    cases q <;> simp

/-- Collapse a finite-tag vector budget into a scalar `ProbOracleComp.IsQueryBounded`. -/
theorem to_isQueryBounded [Fintype Tag] {B : Tag → ℕ} {program : ProbOracleComp spec α}
    (h : IsQueryBoundedBy tag B program) : program.IsQueryBounded (∑ t : Tag, B t) := by
  simpa only [Nat.mul_one] using h.to_isCostBounded (fun _ => 1)

end IsQueryBoundedBy

end Structural

/-! ### Matrix-style composition across simulation -/

section Composition

/-- Matrix-style budget composition for stateless `ProbOracleComp.simulate`. -/
theorem IsQueryBoundedBy.simulate {QIn : Type u} {QOut : Type u'} {TagIn : Type v}
    {TagOut : Type v'} {α : Type} [Fintype TagOut] [DecidableEq TagOut] [DecidableEq TagIn]
    {specIn : QIn → Type} {specOut : QOut → Type} {tagIn : QIn → TagIn} {tagOut : QOut → TagOut}
    (handler : (q : QOut) → ProbOracleComp specIn (specOut q)) (M : TagOut → TagIn → ℕ)
    (hhandler : ∀ q, IsQueryBoundedBy tagIn (M (tagOut q)) (handler q))
    {B : TagOut → ℕ} {program : ProbOracleComp specOut α} (h : IsQueryBoundedBy tagOut B program) :
    IsQueryBoundedBy tagIn (fun t' => ∑ t : TagOut, B t * M t t')
      (ProbOracleComp.simulate handler program) :=
  fun t' => isCostBounded_simulate (fun q => hhandler q t') (h.to_isCostBounded fun t => M t t')

/-- Matrix-style budget composition for stateful `ProbOracleComp.simulateState`. -/
theorem IsQueryBoundedBy.simulateState {QIn QOut ρ α : Type} {TagIn : Type v} {TagOut : Type v'}
    [Fintype TagOut] [DecidableEq TagOut] [DecidableEq TagIn]
    {specIn : QIn → Type} {specOut : QOut → Type} {tagIn : QIn → TagIn} {tagOut : QOut → TagOut}
    (handler : (q : QOut) → StateT ρ (ProbOracleComp specIn) (specOut q)) (M : TagOut → TagIn → ℕ)
    (hhandler : ∀ q s, IsQueryBoundedBy tagIn (M (tagOut q)) ((handler q).run s))
    {B : TagOut → ℕ} {program : ProbOracleComp specOut α}
    (h : IsQueryBoundedBy tagOut B program) (s₀ : ρ) :
    IsQueryBoundedBy tagIn (fun t' => ∑ t : TagOut, B t * M t t')
      ((ProbOracleComp.simulateState handler program).run s₀) :=
  fun t' => IsCostBounded.run_interpret (fun q s => hhandler q s t')
    (h.to_isCostBounded fun t => M t t') s₀

end Composition

end Cslib.ProbOracleComp
