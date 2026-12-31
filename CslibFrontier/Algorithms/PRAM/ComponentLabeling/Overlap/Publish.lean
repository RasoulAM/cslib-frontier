/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Load
import CslibFrontier.Computability.PRAM.BatchParallel

/-!
# Publishing from the two entries of an edge

Each processor checks both entries of one edge. If either endpoint reports
the edge, the processor stores the new report number. Otherwise it copies
the previous number. This uses only exclusive writes even if both endpoints
choose the same edge.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open DyadicTables Segmented
open Function

variable {m H w t q e i : ℕ} {A : History m H} {ρ : View m H}

/-- The seed needs a threshold check. At every other leaf it is part of membership. -/
private def chosen (e i : ℕ) : Term m H :=
  if H = 0 then .ite (read 0 .pres i) (.lt (.lit e) (read 0 .thr i)) (.lit 0)
  else read 0 .pres i

/-- Update one position of the journal. -/
private def updateEdge (m q e : ℕ) : Term m H :=
  if e < m then
    .ite (chosen e (2 * e)) (.lit (q + 1))
      (.ite (chosen e (2 * e + 1)) (.lit (q + 1)) (.get .journal (.lit e)))
  else .lit 0

/-- One publisher at each report deadline. -/
def publisher (m H t : ℕ) : List (Batch (Bank m H)) :=
  match emitting H t with
  | none => []
  | some q => [Batch.fill .journal (2 * m) (updateEdge m q)]

variable (W : Width m H w)
include W

private theorem seed_eval {r : Rows} (leaf : Holds m (ρ ∘ source H 0) r)
    (he : e < m) (hi : i < 2 * m) :
    Eval m w ρ (.ite (read 0 .pres i) (.lt (.lit e) (read 0 .thr i)) (.lit 0))
      (if r.pres i ≠ 0 ∧ e < r.thr i then 1 else 0) := by
  have pres : Eval m w ρ (read 0 .pres i) (r.pres i) := eval_read W leaf .pres hi
  have thr : Eval m w ρ (read 0 .thr i) (r.thr i) := eval_read W leaf .thr hi
  by_cases hp : r.pres i = 0
  · simp only [hp, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    exact pres.no hp (.lit (WordRAM.fits_zero w))
  · simp only [hp, ne_eq, not_false_eq_true, true_and]
    exact pres.yes hp (TableTerm.Computes.lt (.lit (W.index (by omega))) thr)

omit W in
private theorem flag_eq (A : History m H) (q : ℕ) (pos : 0 < H) (edge : i / 2 = e) :
    (A.lists 0 q).pres i =
      if (A.lists 0 q).pres i ≠ 0 ∧ e < (A.lists 0 q).thr i then 1 else 0 := by
  rw [A.lists_step pos]
  let a := A.args 0 q
  change a.pres' i = if a.pres' i ≠ 0 ∧ e < (if a.pres' i ≠ 0 then a.nthr i else 0) then 1 else 0
  by_cases hp : a.pres' i ≠ 0
  · have ok := Nat.one_ne_zero.ite_ne_right_iff.1 hp
    have lt : i / 2 < a.nthr i := ok.2.2.2
    rw [ite_eq_left hp, ite_eq_left ⟨hp, edge ▸ lt⟩, ListPhase.Input.pres', ite_eq_left ok]
  · simp [not_ne_iff.mp hp]

private theorem chosen_eval (leaf : Saved m H 0 (ρ ∘ source H 0) (A.lists 0 q))
    (he : e < m) (hi : i < 2 * m) (edge : i / 2 = e) :
    Eval m w ρ (chosen e i)
      (if (A.lists 0 q).pres i ≠ 0 ∧ e < (A.lists 0 q).thr i then 1 else 0) := by
  rw [chosen]
  split
  · rename_i zero
    exact seed_eval W (fun f => leaf f (Or.inr (Or.inr zero.symm))) he hi
  · rename_i pos
    rw [← flag_eq A q (Nat.pos_of_ne_zero pos) edge]
    have idx : Eval m w ρ (.lit i) i := .lit (W.index hi)
    exact (idx.get (a := source H 0 .pres) hi).congr (leaf .pres (Or.inl rfl) i hi)

private theorem update_eval (V : A.Valid) (h : Snapshot A w t ρ) (hq : q < 2 ^ H)
    (eq : t + 1 = stamp H (q + 1)) (he : e < m) :
    Eval m w ρ (updateEdge m q e) (A.journal (q + 1) e) := by
  have leaf := h.read (Nat.zero_le H) (leaf_ready hq eq)
  have left := chosen_eval W leaf he (show 2 * e < 2 * m by omega) (by omega)
  have right := chosen_eval W leaf he (show 2 * e + 1 < 2 * m by omega) (by omega)
  have new : Eval m w ρ (.lit (q + 1)) (q + 1) := .lit ((W.last (by omega)).of_le hq)
  have hi : e < 2 * m := by omega
  have idx : Eval m w ρ (.lit e) e := .lit (W.index hi)
  have old := (idx.get (a := .journal) hi).congr (h.journal (current_leaf hq eq) e hi)
  have pub : publish id (A.lists 0 q) q (A.journal q) e = A.journal (q + 1) e :=
    V.publish q hq ⟨e, he⟩
  rw [updateEdge, ite_eq_left he, ← pub, publish, id_eq]
  split
  · rename_i pos
    by_cases l : (A.lists 0 q).pres (2 * e) ≠ 0 ∧ e < (A.lists 0 q).thr (2 * e)
    · exact left.yes (Nat.one_ne_zero.ite_ne_right_iff.2 l) new
    · exact left.no (ite_eq_right l)
        (right.yes (Nat.one_ne_zero.ite_ne_right_iff.2 (pos.resolve_left l)) new)
  · rename_i neg
    exact left.no (ite_eq_right (mt Or.inl neg)) (right.no (ite_eq_right (mt Or.inr neg)) old)

private theorem report_step (V : A.Valid) (h : Snapshot A w t ρ)
    (eq : emitting H t = some q) :
    Advances A w t ρ none [Batch.fill .journal (2 * m) (updateEdge m q)] := by
  obtain ⟨hq, end'⟩ := emitting_spec eq
  have fill : Batch.Effect (rows (2 * m)) w mergeSteps mergeRegs ρ
      (Batch.fill .journal (2 * m) (updateEdge m q)) (A.journal (q + 1)) := by
    refine Batch.effect_fill rfl W.slots ?_
    intro e _
    by_cases he : e < m
    · refine ⟨update_eval W V h hq end' he, ?_⟩
      by_cases h0 : H = 0 <;>
        simp only [updateEdge, ite_eq_left he, chosen, h0, ↓reduceIte, read, TableTerm.steps,
          TableTerm.registers] <;> decide
    · rw [updateEdge, ite_eq_right he, History.journal, numbers, dite_eq_right he]
      exact produces_zero rfl
  refine ⟨_, fill.step le_rfl, ?_, ?_⟩
  · intro b hb
    obtain rfl := List.mem_singleton.1 hb
    rfl
  · have p : Published A t ρ := h none
    refine ⟨fun f i hi => ?_, fun u cur e _ => ?_⟩
    · change update ρ .journal _ (.root f) i = _
      rw [update_of_ne (by simp)]
      exact p.1 f i hi
    · change update ρ .journal _ .journal e = _
      rw [update_self, cur.emitted eq]

theorem publisher_spec (V : A.Valid) (h : Snapshot A w t ρ) :
    Advances A w t ρ none (publisher m H t) := by
  rw [publisher]
  cases eq : emitting H t with
  | none =>
    have p : Published A t ρ := h none
    exact ⟨ρ, Batch.Step.idle _, by simp, p.1, fun q cur => p.2 q (cur.idle eq)⟩
  | some q => exact report_step W V h eq

end Cslib.PRAM.ComponentLabeling.Overlap
