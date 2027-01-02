/-
Copyright (c) 2026 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BlumComplexity.Basic

/-!
# Evaluation within a Blum cost bound

The second Blum axiom gives a total test for halting within a budget. On a positive answer,
the first axiom permits running the program to completion. A missed budget gives `none`,
which is distinct from a successful result of `some 0`.

## Main definitions

* `Cslib.BlumComplexity.BlumMeasure.Halts`: halting within a given cost.
* `Cslib.BlumComplexity.BlumMeasure.evalWithin`: the optional output within a given cost.

## Main results

* `Cslib.BlumComplexity.BlumMeasure.evalWithin_eq_some_iff`: a successful answer has both the
  asserted output and a cost within the budget.
* `Cslib.BlumComplexity.BlumMeasure.computable_evalWithin`: bounded evaluation is computable.

## References

* [M. Blum, *A machine-independent theory of the complexity of recursive functions*][Blum1967]
-/

public section

namespace Cslib.BlumComplexity.BlumMeasure

open Nat.Partrec (Code)

variable (Φ : BlumMeasure)

/-- Program `c` halts on `x` within cost `b`. -/
abbrev Halts (c : Code) (x b : ℕ) : Prop := ∃ m ∈ Φ.cost c x, m ≤ b

variable {Φ} in
/-- Halting within a budget implies that the evaluation is defined. -/
theorem Halts.dom_eval {c : Code} {x b : ℕ} (h : Φ.Halts c x b) : (c.eval x).Dom := by
  obtain ⟨m, hm, -⟩ := h
  exact (Φ.dom_cost_iff c x).1 (Part.dom_iff_mem.2 ⟨m, hm⟩)

/-- The bounded-halting test with computable code, input and budget. -/
theorem computablePred_halts {α : Type*} [Primcodable α] {c : α → Code} {x b : α → ℕ}
    (hc : Computable c) (hx : Computable x) (hb : Computable b) :
    ComputablePred fun a => Φ.Halts (c a) (x a) (b a) :=
  Φ.computablePred_cost_le.comp ((hc.pair hx).pair hb)

/-- The output of `c` on `x` if it halts within cost `b`, and `none` otherwise. -/
noncomputable def evalWithin (c : Code) (x b : ℕ) : Option ℕ :=
  @dite _ (Φ.Halts c x b) (Classical.dec _) (fun h => some ((c.eval x).get h.dom_eval))
    fun _ => none

variable {Φ} in
/-- Bounded evaluation returns `z` exactly when the run is within budget and returns `z`. -/
theorem evalWithin_eq_some_iff {c : Code} {x b z : ℕ} :
    Φ.evalWithin c x b = some z ↔ Φ.Halts c x b ∧ z ∈ c.eval x := by
  by_cases h : Φ.Halts c x b
  · simp only [evalWithin, h, ↓reduceDIte, Option.some.injEq, true_and]
    exact ⟨fun he => he ▸ Part.get_mem h.dom_eval,
      fun hz => Part.mem_unique (Part.get_mem h.dom_eval) hz⟩
  · simp [evalWithin, h]

/-- Bounded evaluation is computable: run the code only when the cost test succeeds. -/
theorem computable_evalWithin {α : Type*} [Primcodable α] {c : α → Code} {x b : α → ℕ}
    (hc : Computable c) (hx : Computable x) (hb : Computable b) :
    Computable fun a => Φ.evalWithin (c a) (x a) (b a) := by
  obtain ⟨d, hd, hdp⟩ := ComputablePred.computable_iff.1 (Φ.computablePred_halts hc hx hb)
  have hsome : Computable₂ (fun (_ : α) (v : ℕ) => some v) :=
    Primrec.option_some.to_comp.comp Computable.snd
  have heval : Partrec fun a => ((c a).eval (x a)).map some :=
    (Code.eval_part.comp hc hx).map hsome
  refine (Partrec.cond hd heval (Partrec.const' (Part.some none))).of_eq_tot fun a => ?_
  have ha : Φ.Halts (c a) (x a) (b a) ↔ d a = true := (congrFun hdp a).to_iff
  cases hda : d a with
  | false =>
    have hn : ¬ Φ.Halts (c a) (x a) (b a) := fun h => Bool.false_ne_true (hda ▸ ha.1 h)
    change Φ.evalWithin (c a) (x a) (b a) ∈ Part.some none
    simp [evalWithin, hn]
  | true =>
    have h := ha.2 hda
    have hv := Part.get_mem h.dom_eval
    change Φ.evalWithin (c a) (x a) (b a) ∈ ((c a).eval (x a)).map some
    rw [evalWithin_eq_some_iff.2 ⟨h, hv⟩]
    exact Part.mem_map some hv

end Cslib.BlumComplexity.BlumMeasure
