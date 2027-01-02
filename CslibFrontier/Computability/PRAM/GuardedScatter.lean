/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.StageSpec

/-!
# Filtered exclusive scatter

The condition, destination address and value are lane expressions. A discarded
lane evaluates only the condition. Address bounds and injectivity are required
only on the selected entries, and other words are preserved.

## Main results

* `scatterIf_spec_of_cost` allows different time bounds on each lane.
* `scatterIf_spec` gives a framed specification under either write rule.
-/

public section

namespace Cslib.PRAM

variable {n P M w : ℕ}

/-- One lane per candidate. A nonzero guard enables its store. Statically
selected lanes can omit the guard. -/
@[expose] def scatterIf (guard address value : Fin n → Expr)
    (always : Fin n → Bool := fun _ => false) : Stage P :=
  Stage.prefix P fun i =>
    let store := Lane.store (address i) (value i)
    if always i then store else .branch (guard i) store .idle

namespace Evaluates

private theorem selected {mem : Memory M w} {test addr data : Expr} {dest : Fin M}
    (always : Bool) {b t r s u d v : ℕ}
    (check : always = false → ∃ a, Evaluates mem test a t r ∧ a ≠ 0)
    (target : Evaluates mem addr dest.val s u) (write : Evaluates mem data b d v) :
    ∃ result, (if always then Lane.store addr data else .branch test (.store addr data) .idle).eval
        mem = some result ∧
      (∃ wr, result.value = some wr ∧ wr.address = dest ∧ wr.word.val = b) ∧
      result.steps ≤ (if always then 0 else t + 1) + (s + d + 1) ∧
      result.registers ≤ max r (max u (v + 1)) := by
  obtain ⟨res, run, ⟨wr, eq, he, hv⟩, time, live⟩ := target.store write dest.isLt
  split
  · exact ⟨res, run, ⟨wr, eq, Fin.ext he, hv⟩, time.trans (Nat.le_add_left ..),
      live.trans (le_max_right ..)⟩
  next h =>
    obtain ⟨a, eval, pos⟩ := check (Bool.eq_false_iff.mpr h)
    obtain ⟨out, ok, val, st, reg⟩ := eval.branch (yes := .store addr data) (no := .idle)
      ⟨res, by rwa [ite_eq_right pos], eq, time, live⟩
    exact ⟨out, ok, ⟨wr, val, Fin.ext he, hv⟩, st, reg⟩

end Evaluates

/-- Charge a uniform bound on the sum of the test, address and value costs
on each lane. The most expensive expressions can occur on different lanes.
A static store is selected without evaluating or charging for a guard. -/
theorem scatterIf_spec_of_cost {mem : Memory M w} {guard address value : Fin n → Expr}
    {selected : Fin n → Prop} {dest : (i : Fin n) → selected i → Fin M}
    {always : Fin n → Bool} (enabled : ∀ i, always i → selected i)
    {data t s d : Fin n → ℕ} {written : Set (Fin M)} {k r u v : ℕ}
    (lanes : n ≤ P)
    (check : ∀ i, always i = false → ∃ a, Evaluates mem (guard i) a (t i) r ∧ (a ≠ 0 ↔ selected i))
    (target : ∀ i h, Evaluates mem (address i) (dest i h).val (s i) u)
    (write : ∀ i, selected i → Evaluates mem (value i) (data i) (d i) v)
    (budget : ∀ i, (if always i then 0 else t i + 1) + (s i + d i + 1) ≤ k)
    (within : ∀ i h, dest i h ∈ written)
    (unique : ∀ i j hi hj, dest i hi = dest j hj → i = j) (rule : WriteRule) :
    (Program.stage (scatterIf guard address value always) : Program P).FramedSpec rule mem written
      ⟨1 + k, 1 + n * k, M + n * max r (max u (v + 1))⟩
      (fun m => ∀ i h, (m (dest i h)).val = data i) := by
  have localRun (i) :
      ∃ result, (if always i then Lane.store (address i) (value i) else
          .branch (guard i) (.store (address i) (value i)) .idle).eval mem = some result ∧
        (∀ wr, result.value = some wr → ∃ h, wr.address = dest i h) ∧
        (∀ hi : selected i, ∃ wr, result.value = some wr ∧ wr.address = dest i hi ∧
          wr.word.val = data i) ∧
        result.steps ≤ k ∧ result.registers ≤ max r (max u (v + 1)) := by
    by_cases ok : selected i
    · have tested (dyn : always i = false) : ∃ a, Evaluates mem (guard i) a (t i) r ∧ a ≠ 0 := by
        obtain ⟨a, eval, iff⟩ := check i dyn
        exact ⟨a, eval, iff.mpr ok⟩
      obtain ⟨out, run, ⟨wr, eq, addr, val⟩, cost⟩ :=
        Evaluates.selected (always i) tested (target i ok) (write i ok)
      refine ⟨out, run, ?_, fun _ => ⟨wr, eq, addr, val⟩, cost.1.trans (budget i), cost.2⟩
      intro wr' eq'
      cases Option.some.inj (eq.symm.trans eq')
      exact ⟨ok, addr⟩
    · have dyn := Bool.eq_false_iff.mpr (mt (enabled i) ok)
      obtain ⟨a, eval, iff⟩ := check i dyn
      rw [ite_eq_right (mt (enabled i) ok)]
      have zero : a = 0 := Classical.byContradiction fun h => ok (iff.mp h)
      obtain ⟨out, run, eq, time, regs⟩ := eval.branch
        (yes := .store (address i) (value i)) (no := .idle) (t₂ := 0) (r₂ := 0)
        ⟨_, by rw [ite_eq_left zero]; exact Lane.eval_idle mem, rfl, le_rfl, le_rfl⟩
      have := budget i
      simp only [dyn, Bool.false_eq_true, ↓reduceIte] at this
      exact ⟨out, run, by simp [eq], fun h => (ok h).elim, by omega, by omega⟩
  choose out run addr dataEq cost using localRun
  have exclusive : Stage.Exclusive out := by
    intro i j a b ha hb equal
    obtain ⟨hi, ai⟩ := addr i a ha
    obtain ⟨hj, bj⟩ := addr j b hb
    exact unique i j hi hj (ai.symm.trans (equal.trans bj))
  unfold scatterIf
  refine Stage.prefix_framedSpec lanes out run (fun _ => exclusive) ?_
    (fun i => (cost i).1) (fun i => (cost i).2) ?_
  · intro i wr eq
    obtain ⟨h, loc⟩ := addr i wr eq
    exact loc.symm ▸ within i h
  · intro after spec i h
    obtain ⟨wr, submission, loc, eq⟩ := dataEq i h
    rw [← loc, spec.written exclusive submission, eq]

/-- An exclusive scatter whose selected destinations all lie in `written`.
The guard is evaluated on every lane. Only the selected lanes need to
evaluate valid address and data expressions. -/
theorem scatterIf_spec {mem : Memory M w} {guard address value : Fin n → Expr}
    {selected : Fin n → Prop} {dest : (i : Fin n) → selected i → Fin M}
    {data : Fin n → ℕ} {written : Set (Fin M)} {t r s u d v : ℕ}
    (lanes : n ≤ P) (check : ∀ i, ∃ a, Evaluates mem (guard i) a t r ∧ (a ≠ 0 ↔ selected i))
    (target : ∀ i h, Evaluates mem (address i) (dest i h).val s u)
    (write : ∀ i, selected i → Evaluates mem (value i) (data i) d v)
    (within : ∀ i h, dest i h ∈ written)
    (unique : ∀ i j hi hj, dest i hi = dest j hj → i = j) (rule : WriteRule) :
    (Program.stage (scatterIf guard address value) : Program P).FramedSpec rule mem written
      ⟨1 + (t + 1 + (s + d + 1)), 1 + n * (t + 1 + (s + d + 1)),
        M + n * max r (max u (v + 1))⟩
      (fun m => ∀ i h, (m (dest i h)).val = data i) :=
  scatterIf_spec_of_cost (always := fun _ => false) (fun _ h => by contradiction)
    (t := fun _ => t) (s := fun _ => s) (d := fun _ => d)
    lanes (fun i _ => check i) target write (fun _ => le_rfl) within unique rule

end Cslib.PRAM
