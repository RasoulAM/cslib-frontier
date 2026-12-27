/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Query budgets with a potential on the result

A stateful handler may make an extra call the first time it sees a request. Charging that call
on every request overestimates the total. Give the initial state one unit of potential and the
state after the extra call zero. A step can spend its ordinary allowance and the potential it
consumes. The unused potential must still be available to the next step.

The bound here accounts for both the caller's budget and the potential. In contrast,
`ProbOracleComp.simulateState_isCostBounded_potential` in `Oracle.QueryCount.Potential` pays
for the entire simulation from the initial potential using a bound on continuations.

## Main definitions

* `Cslib.OracleComp.IsCostBoundedWithPotential` charges each path for its calls and the
  potential of its return value.

## Main results

* `Cslib.OracleComp.IsCostBoundedWithPotential.bind` lets the second program spend the
  potential left by the first.
* `Cslib.OracleComp.IsCostBounded.run_interpret_withPotential` transfers a caller's budget
  across a stateful handler while preserving the potential of the final state.
-/

public section

namespace Cslib.OracleComp

universe u v

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α β : Type v}

/-- On each path returning `a`, the cost of its calls plus `Φ a` is at most the budget.
Every possible reply to a call must respect the remaining budget. -/
inductive IsCostBoundedWithPotential (cost : ι → ℕ) (Φ : α → ℕ) : OracleComp spec α → ℕ → Prop
  /-- A return pays only for the potential of its value. -/
  | pure (a : α) (n : ℕ) (h : Φ a ≤ n) : IsCostBoundedWithPotential cost Φ (pure a) n
  /-- Pay for the call and reserve the same remaining budget for every reply. -/
  | liftBind (q : ι) (cont : spec q → OracleComp spec α) (n : ℕ)
      (hcont : ∀ a, IsCostBoundedWithPotential cost Φ (cont a) n) :
      IsCostBoundedWithPotential cost Φ (OracleComp.query q >>= cont) (n + cost q)

variable {cost : ι → ℕ} {Φ : α → ℕ} {program : OracleComp spec α} {n m : ℕ}

namespace IsCostBoundedWithPotential

/-- Increasing the budget preserves the bound. -/
theorem mono (h : IsCostBoundedWithPotential cost Φ program n) (hnm : n ≤ m) :
    IsCostBoundedWithPotential cost Φ program m := by
  induction h generalizing m with
  | pure a n ha => exact .pure a m (ha.trans hnm)
  | liftBind q cont n _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + cost q := ⟨m - cost q, by omega⟩
    exact .liftBind q cont m fun a => ih a (by omega)

/-- Discarding the potential leaves an ordinary bound on the calls. -/
theorem toIsCostBounded (h : IsCostBoundedWithPotential cost Φ program n) :
    IsCostBounded cost program n := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind q cont n _ ih => exact .liftBind q cont n ih

/-- Every possible result carries at most the initial budget. This bounds the final
size of a state when its potential counts stored entries. -/
theorem potential_le_of_mem_support (h : IsCostBoundedWithPotential cost Φ program n)
    {a : α} (ha : a ∈ support program) : Φ a ≤ n := by
  induction h with
  | pure x n hx =>
    have he : a = x := ha
    exact he.symm ▸ hx
  | liftBind q cont n _ ih =>
    obtain ⟨z, _, hz⟩ := mem_supportWith_bind_iff.mp ha
    exact (ih z hz).trans (Nat.le_add_right _ _)

/-- It suffices to reserve potential for results that the program can actually return. -/
theorem of_isCostBounded_support (h : IsCostBounded cost program n)
    (hΦ : ∀ a ∈ support program, Φ a ≤ m) :
    IsCostBoundedWithPotential cost Φ program (m + n) := by
  induction h with
  | pure a n => exact .pure a _ ((hΦ a rfl).trans (Nat.le_add_right _ _))
  | liftBind q cont n _ ih =>
    rw [← Nat.add_assoc]
    exact .liftBind q cont _ fun a => ih a fun b hb =>
      hΦ b (mem_supportWith_bind_iff.mpr ⟨a, by simp, hb⟩)

/-- With zero potential the two budget predicates agree. -/
@[simp] theorem zero_iff :
    IsCostBoundedWithPotential cost (fun _ => 0) program n ↔ IsCostBounded cost program n := by
  refine ⟨toIsCostBounded, fun h => ?_⟩
  simpa only [zero_add] using
    of_isCostBounded_support (Φ := fun _ => 0) (m := 0) h (fun _ _ => le_rfl)

/-- The continuation may spend `m` in addition to the potential of its input. -/
theorem bind {Ψ : β → ℕ} {next : α → OracleComp spec β}
    (h : IsCostBoundedWithPotential cost Φ program n)
    (hnext : ∀ a, IsCostBoundedWithPotential cost Ψ (next a) (m + Φ a)) :
    IsCostBoundedWithPotential cost Ψ (program >>= next) (n + m) := by
  induction h with
  | pure a n h => exact (hnext a).mono (by omega)
  | liftBind q cont n _ ih =>
    rw [show n + cost q + m = n + m + cost q by omega]
    exact .liftBind q _ (n + m) ih

/-- Pull the potential back along a deterministic output map. -/
theorem map {Ψ : β → ℕ} (f : α → β)
    (h : IsCostBoundedWithPotential cost (fun a => Ψ (f a)) program n) :
    IsCostBoundedWithPotential cost Ψ (f <$> program) n := by
  rw [← bind_pure_comp]
  simpa using h.bind (m := 0) fun a => .pure (f a) _ (by simp)

end IsCostBoundedWithPotential

/-- Suppose a handler answering `q` from `s` pays for its calls and the potential of its
next state out of `cost q + Φ s`. Then the total call cost plus the final potential fits in
the caller's budget plus the initial potential. -/
theorem IsCostBounded.run_interpret_withPotential {κ : Type u} {target : OracleSpec.{u, v} κ}
    {cost' : κ → ℕ} {σ : Type v} {handler : (q : ι) → StateT σ (OracleComp target) (spec q)}
    (h : IsCostBounded cost program n) (Φ : σ → ℕ)
    (hstep : ∀ q s, IsCostBoundedWithPotential cost' (fun x : spec q × σ => Φ x.2)
      ((handler q).run s) (cost q + Φ s)) (s : σ) :
    IsCostBoundedWithPotential cost' (fun x : α × σ => Φ x.2)
      ((OracleComp.interpret handler program).run s) (n + Φ s) := by
  induction h generalizing s with
  | pure a n => exact .pure (a, s) _ (Nat.le_add_left _ _)
  | liftBind q cont n _ ih =>
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
    exact ((hstep q s).bind fun x => ih x.1 x.2).mono (by omega)

-- The same program and budget can suffice for the calls alone and fail once
-- we charge for retaining the result.
private example :
    let p : OracleComp (fun _ : Unit => Bool) Bool := query ()
    IsQueryBounded p 1 ∧
      ¬ IsCostBoundedWithPotential (fun _ => 1) (fun b => if b then 2 else 0) p 1 := by
  intro p
  refine ⟨IsCostBounded.query (), fun h => ?_⟩
  have := h.potential_le_of_mem_support (a := true) (by simp [p])
  exact Nat.not_succ_le_self _ this

end Cslib.OracleComp
