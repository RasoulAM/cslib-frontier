/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Dedup

/-!
# Evaluating a clause

Basic facts about `Cslib.Logic.PL.Clause.eval`, complementing
`Cslib.Logic.PL.Clause.eval_eq_true_iff`: monotonicity under literal-set inclusion, a clause is
false exactly when every literal is read against its polarity, and its value depends only on the
values of its variables. They live in this leaf module rather than in
`CslibFrontier.Logics.Propositional.CNF`, which is widely imported.
The module also gives the composition law for relabelling and characterizes membership of a
signed literal after relabelling.

## Main results

* `Cslib.Logic.PL.Clause.eval_eq_true_of_subset`: satisfaction is monotone in the clause's literal
  set.
* `Cslib.Logic.PL.Clause.eval_eq_false_iff`: a clause is false iff each of its literals is false.
* `Cslib.Logic.PL.Clause.eval_append`: appending two clauses evaluates to the disjunction of their
  evaluations.
* `Cslib.Logic.PL.Clause.eval_congr`: a clause depends only on the values of its variables.
* `Cslib.Logic.PL.Clause.relabel_comp` and `Cslib.Logic.PL.CNF.relabel_comp` combine two
  successive variable maps.
* `Cslib.Logic.PL.CNF.ne_nil_of_not_satisfiable`: an unsatisfiable CNF is nonempty.
-/

public section

namespace Cslib.Logic.PL

/-- If every literal of `c` belongs to `d`, any assignment satisfying `c` satisfies `d`. -/
theorem Clause.eval_eq_true_of_subset {V : Type*} [DecidableEq V] {c d : Clause V}
    (hsub : c.toFinset ⊆ d.toFinset) {σ : V → Bool} (hc : c.eval σ = true) :
    d.eval σ = true := by
  obtain ⟨l, hl, hσ⟩ := (Clause.eval_eq_true_iff σ c).mp hc
  exact (Clause.eval_eq_true_iff σ d).mpr
    ⟨l, List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hl)), hσ⟩

/-- A clause is false exactly when each of its literals is read against its polarity. -/
theorem Clause.eval_eq_false_iff {V : Type*} (σ : V → Bool) (c : Clause V) :
    c.eval σ = false ↔ ∀ l ∈ c, σ l.1 = !l.2 := by
  rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
  simp only [not_exists, not_and]
  refine forall₂_congr fun l _ => ?_
  cases σ l.1 <;> cases l.2 <;> simp

/-- Appending two clauses evaluates to the disjunction of their evaluations. -/
theorem Clause.eval_append {V : Type*} (σ : V → Bool) (c₁ c₂ : Clause V) :
    (c₁ ++ c₂).eval σ = (c₁.eval σ || c₂.eval σ) := by
  simp [Clause.eval]

/-- A clause only depends on the values of its variables. -/
theorem Clause.eval_congr {V : Type*} {σ τ : V → Bool} {c : Clause V}
    (h : ∀ l ∈ c, σ l.1 = τ l.1) : c.eval σ = c.eval τ := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_right fun hl => by rw [h l hl]


/-- The number of satisfied clauses in a CNF depends only on the values of its variables. -/
theorem CNF.countP_eval_congr {V : Type*} {σ τ : V → Bool} {φ : CNF V}
    (h : ∀ v ∈ φ.vars, σ v = τ v) :
    φ.countP (Clause.eval σ) = φ.countP (Clause.eval τ) := by
  refine List.countP_congr fun c hc => ?_
  have hc' : CNF.eval σ [c] = CNF.eval τ [c] := CNF.eval_congr fun v hv => by
    obtain ⟨d, hd, b, hb⟩ := CNF.mem_vars.1 hv
    rw [List.mem_singleton.1 hd] at hb
    exact h v (CNF.mem_vars.2 ⟨c, hc, b, hb⟩)
  simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true] at hc'
  rw [hc']

/-- An unsatisfiable CNF is nonempty, since the empty CNF is vacuously satisfied. -/
theorem CNF.ne_nil_of_not_satisfiable {V : Type*} {φ : CNF V} (hunsat : ¬ φ.Satisfiable) :
    φ ≠ [] :=
  fun h => hunsat ⟨fun _ => false, by subst h; rfl⟩

/-- Relabelling a clause twice is relabelling by the composite map. -/
theorem Clause.relabel_comp {V W X : Type*} (c : Clause V) (f : V → W) (g : W → X) :
    (c.relabel f).relabel g = c.relabel (g ∘ f) := by
  simp only [Clause.relabel, List.map_map, Prod.map_comp_map, Function.comp_id]

/-- Relabelling a CNF twice is relabelling by the composite map. -/
theorem CNF.relabel_comp {V W X : Type*} (φ : CNF V) (f : V → W) (g : W → X) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  simp only [CNF.relabel, List.map_map, Function.comp_def, Clause.relabel_comp]

/-- A literal belongs to a relabelled clause exactly when it has a preimage with the same sign. -/
theorem Clause.mem_relabel_iff {V W : Type*} {f : V → W} {c : Clause V} {w : W} {b : Bool} :
    (w, b) ∈ c.relabel f ↔ ∃ u, (u, b) ∈ c ∧ f u = w := by
  simp only [relabel, List.mem_map, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq,
    ← and_assoc, exists_eq_right]

end Cslib.Logic.PL
