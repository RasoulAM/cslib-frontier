/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RoundTable

/-!
# Resolving each job once

A job's type rows precede its syntax in memory. The base of each instance
is independent of the signature stored there. Resolved syntax is therefore
reusable when replacing every descriptor in the input prefix.

## Main results

* `RoundTable.template_spec` resolves the syntax with blank input slots.
* `RoundTable.refresh_spec` preserves that layout for any new snapshot.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped ScopedRow

namespace RoundTable

variable {b k : ℕ} {r : Region}

/-- Number of rows occupied by all instances of this job. -/
@[expose] def copies (b : ℕ) (r : Region) := r.reads.length * (b + 1)

theorem copies_lt (b : ℕ) (r : Region) : copies b r < size b r := by
  rw [size, copies, Region.term_nodeCount]
  apply Nat.lt_add_of_pos_right
  cases r <;> simp [Term.nodeCount]

theorem size_pos (b : ℕ) (r : Region) : 0 < size b r :=
  Nat.zero_lt_of_lt (copies_lt b r)

/-- The first syntax row, immediately after the input slots. -/
@[expose] def resultRow (b : ℕ) (r : Region) : Fin (size b r) :=
  ⟨_, copies_lt b r⟩

private theorem scoped_lcAt {d : ℕ} (ok : r.Scoped d k) : r.LcAt d := by
  induction r generalizing d with
  | bvar i => exact decide_eq_true ok
  | fvar _ => rfl
  | abs _ ih => exact ih ok
  | app _ _ fn arg => exact Bool.and_eq_true_iff.mpr ⟨fn ok.1, arg ok.2⟩

private def rejectJob (b : ℕ) (r : Region) : ResolvedLayout.Input (size b r) :=
  ⟨fun i => .arrow i i, resultRow b r⟩

private theorem rejectJob_unsat {Base X : Type*} (b : ℕ) (r : Region)
    (τ : Fin (2 * size b r) → Mono Base X) :
    ¬ (((rejectJob b r).rows (resultRow b r)).constraint (resultRow b r)).Holds τ := by
  intro h
  have hd := congrArg Ty.arrowDepth h
  simp only [Ty.arrowDepth] at hd
  omega

/-- Static data of a job. Unscoped regions fail closed to unsatisfiable rows. -/
def template (b : ℕ) (r : Region) : ResolvedLayout.Input (size b r) :=
  let prepared : Option (ResolvedLayout.Input (size b r)) :=
    (inputs (fun _ => Slot.blank b) r).prepare (Region.term 0 0 r)
  if r.LcAt 0 then prepared.getD (rejectJob b r) else rejectJob b r

theorem template_spec (b : ℕ) (ok : Region.Scoped 0 k r) :
    Nonempty ((inputs (fun _ => Slot.blank b) r).Layout
      (Region.term 0 0 r) (template b r)) := by
  let p := inputs (fun _ => Slot.blank b) r
  have scopedTerm : (Region.term 0 0 r).LcAt p.roots.length := by
    simpa [p, inputs, Pool.uniform] using Region.term_scoped ok
  obtain ⟨data, ran, layout⟩ := Pool.prepare_spec scopedTerm
  rw [template, ite_eq_left (scoped_lcAt ok)]
  erw [ran]
  exact layout

theorem template_root (b : ℕ) (ok : Region.Scoped 0 k r) :
    (template b r).root = resultRow b r := by
  obtain ⟨lay⟩ := template_spec b ok
  have pos := lay.port_eq .result
  rw [ResolvedLayout.ports_result, resultPort_val, TypeSlot.position, Nat.add_zero] at pos
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) pos)

/-- An unscoped region fails closed in `template`: its rows admit no valuation. -/
theorem template_unsat_of_not_lcAt {Base X : Type*} (b : ℕ) {r : Region} (h : ¬ r.LcAt 0)
    (τ : Fin (2 * size b r) → Mono Base X) :
    ¬ ∀ i, (((template b r).rows i).constraint i).Holds τ := by
  intro hold
  have hrow := hold (resultRow b r)
  rw [template, ite_eq_right h] at hrow
  exact rejectJob_unsat b r τ hrow

/-- Replace just the prefix with the caller's independent instances. -/
@[expose] def refresh (table : ℕ → Slot b) (r : Region) : ResolvedLayout.Input (size b r) :=
  let tmpl := template b r
  let start := copies b r
  let graph := (inputs table r).edges.row (Fin.castAdd (Region.term 0 0 r).nodeCount)
  ⟨Fin.addCases (m := start) graph (fun i => tmpl.rows (i.natAdd start)), tmpl.root⟩

theorem refresh_term (table : ℕ → Slot b) (i : Fin (Region.term 0 0 r).nodeCount) :
    (refresh table r).rows (i.natAdd (copies b r)) =
      (template b r).rows (i.natAdd (copies b r)) := by
  dsimp only [refresh]
  erw [Fin.addCases_right i]

/-- An unscoped region fails closed in `refresh` for every slot table: its syntax
rows inherit the unsatisfiable fallback from `template`. -/
theorem refresh_unsat_of_not_lcAt {Base X : Type*} (table : ℕ → Slot b) {r : Region}
    (h : ¬ r.LcAt 0) (τ : Fin (2 * size b r) → Mono Base X) :
    ¬ ∀ i, (((refresh table r).rows i).constraint i).Holds τ := by
  intro hold
  have hpos : 0 < (Region.term 0 0 r).nodeCount := by
    have := copies_lt b r
    rw [size, copies] at this
    omega
  let j0 : Fin (Region.term 0 0 r).nodeCount := ⟨0, hpos⟩
  have hj0 : j0.natAdd (copies b r) = resultRow b r := Fin.ext (by simp [j0, resultRow])
  have hrow := hold (resultRow b r)
  rw [← hj0, refresh_term, hj0, template, ite_eq_right h] at hrow
  exact rejectJob_unsat b r τ hrow

theorem refresh_spec (table : ℕ → Slot b) (ok : Region.Scoped 0 k r) :
    Nonempty ((inputs table r).Layout (Region.term 0 0 r) (refresh table r)) := by
  obtain ⟨blank⟩ := template_spec b ok
  obtain ⟨src, pre⟩ := blank.src.replace (other := (refresh table r).rows) (by
    erw [blank.preorder]
    intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact refresh_term table j)
  refine ⟨src, pre.trans blank.preorder, fun i => ?_⟩
  dsimp only [refresh]
  erw [Fin.addCases_left i]

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
