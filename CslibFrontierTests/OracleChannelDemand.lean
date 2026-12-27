/-
Copyright (c) 2026 Devon Tuma, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Demand
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedBy
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Potential
import CslibFrontier.Foundations.Control.Monad.FindM
import CslibFrontier.Languages.Probabilistic.Traverse.FindM
import CslibFrontier.Languages.Probabilistic.QueriesWith.Cost
import Mathlib.Data.Fintype.BigOperators

/-!
# Oracle channel demand, `findM?`, `findSomeM?`, and `queriesWith` cost tests

Exercises off-diagonal channel demand matrices and composition, and checks `List.findM?`,
`List.findSomeM?`, `OracleComp.queriesWith`, and `IsCostBounded` boundary and attainment cases
under `module` encapsulation. Also checks `ProbOracleComp.IsQueryBoundedBy` and
`ProbOracleComp.simulateState_isCostBounded_potential` tightness, off-diagonal stateful matrix
transfer, and scoped `grind` witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleChannelDemand

open Cslib Cslib.OracleComp
open Cslib.ForMathlib.List (findM?_cons)

/-! ### Off-diagonal channel demand -/

private abbrev Spec := fun _ : Bool => Unit

private def calls : List Bool → OracleComp Spec Unit
  | [] => pure ()
  | q :: qs => query (spec := Spec) q >>= fun _ => calls qs

private def charge (j q : Bool) : ℕ := if q = j then 1 else 0

private theorem bound (qs : List Bool) (j : Bool) :
    IsCostBounded (charge j) (calls qs) (qs.count j) := by
  induction qs with
  | nil => exact .pure () 0
  | cons q qs ih =>
    simpa [calls, List.count_cons, charge, beq_iff_eq] using
      (IsCostBounded.liftBind (cost := charge j) q (fun _ : Unit => calls qs) (qs.count j)
        (fun _ => ih))

private def expand (q : Bool) := if q then [false, false, false] else [false, true, true]

private def d (q j : Bool) := (expand q).count j

private theorem perCall (q j : Bool) :
    IsCostBounded (charge j) (calls (expand q)) (∑ i, charge i q * d i j) := by
  cases q <;> cases j <;> simpa [Fintype.sum_bool, charge, d] using bound (expand _) _

private def source := [false, false, true, true, true]

example (j : Bool) :
    IsCostBounded (charge j) (interpret (fun q => calls (expand q)) (calls source))
      (if j then 4 else 11) := by
  have h := IsCostBounded.interpret_demand charge charge d (fun q => calls (expand q))
    perCall (bound source) j
  cases j <;> simpa [Fintype.sum_bool, source, d, expand] using h

private def countCalls (q : Bool) : StateM (ℕ × ℕ) Unit := fun (left, right) =>
  ((), if q then (left, right + 1) else (left + 1, right))

example : (interpret countCalls
    (interpret (fun q => calls (expand q)) (calls source))).run (0, 0) = ((), (11, 4)) := by
  simp only [StateT.run, expand, source, calls, bind_pure_comp, id_map', interpret_bind,
    interpret_query, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rfl

example : (interpret countCalls (interpret (fun q => calls [!q])
    (interpret (fun q => calls (expand q)) (calls source)))).run (0, 0) = ((), (4, 11)) := by
  simp only [StateT.run, calls, bind_pure_comp, id_map', expand, source, interpret_bind,
    interpret_query, Bool.false_eq_true, ↓reduceIte, bind_assoc, Bool.not_false, Bool.not_true]
  rfl

example (j : Bool) :
    IsCostBounded (charge j)
      (interpret (fun q => calls [!q]) (interpret (fun q => calls (expand q)) (calls source)))
      (if j then 11 else 4) := by
  let swap (i k : Bool) := charge k (!i)
  have hs (q k : Bool) : IsCostBounded (charge k) (calls [!q]) (∑ i, charge i q * swap i k) := by
    refine (bound [!q] k).mono ?_
    cases q <;> cases k <;> decide
  have h := IsCostBounded.interpret_interpret_demand charge charge charge d swap
    (fun q => calls (expand q)) (fun q => calls [!q]) perCall hs (bound source) j
  cases j <;> simpa [Fintype.sum_bool, source, d, expand, swap, charge] using h

example (p : OracleComp (fun _ : Unit => Bool) Bool) (n : ℕ)
    (bounded : p.IsQueryBounded n) (j : ℕ) : IsCostBounded (fun _ : Unit => j + 1)
      (interpret (fun q : Unit => query (spec := fun _ : Unit => Bool) q) p)
      (n * (j + 1)) := by
  have perCall (q : Unit) (k : ℕ) : IsCostBounded (fun _ => k + 1)
      (query (spec := fun _ : Unit => Bool) q) (∑ _i : Unit, 1 * (k + 1)) := by
    simpa using (IsCostBounded.query (spec := fun _ : Unit => Bool) (cost := fun _ => k + 1) q)
  simpa using IsCostBounded.interpret_demand (I := Unit) (J := ℕ) (fun _ _ => 1)
    (fun j _ => j + 1) (fun _ j => j + 1) (budget := fun _ => n)
    (fun q : Unit => query (spec := fun _ : Unit => Bool) q)
    perCall (fun _ => bounded) j

/-! ### `List.findM?` oracle rules -/

example :
    evalPure (spec := fun _ : ℕ => ℕ) (fun n => n * n)
      ([1, 2, 3, 4].findM? fun x => (fun y => decide (y = 9)) <$> query x) = some 3 ∧
    evalPure (spec := fun _ : ℕ => ℕ) (fun n => n * n)
      ([1, 2, 4].findM? fun x => (fun y => decide (y = 9)) <$> query x) = none ∧
    evalPure (spec := fun _ : ℕ => ℕ) (fun n => n % 3)
      ([4, 6, 5, 9].findM? fun x => (fun y => decide (y = 0)) <$> query x) = some 6 := by
  simp

example (xs : List ℕ) :
    IsQueryBounded (spec := fun _ : ℕ => ℕ)
      (xs.findM? fun x => do
        let a ← query (spec := fun _ : ℕ => ℕ) x
        let b ← query (spec := fun _ : ℕ => ℕ) a
        return decide (b = 0)) (xs.length * 2) :=
  IsCostBounded.findM? fun x _ =>
    IsCostBounded.bind (cost := fun _ : ℕ => 1) (n := 1) (m := 1)
      (IsCostBounded.query x) fun a =>
        IsCostBounded.bind (cost := fun _ : ℕ => 1) (n := 1) (m := 0)
          (IsCostBounded.query a) fun _ => .pure _ 0

example (a : ℕ) (as : List ℕ) :
    IsQueryBounded (spec := fun _ : ℕ => Bool)
      ((a :: as).findM? fun x => (fun _ => true) <$> query x) 1 := by
  rw [findM?_cons, bind_map_left]
  exact IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun _ => .pure _ _⟩

-- Tightness and negative query-predicate boundaries.
example : ¬ IsQueryBounded (spec := fun _ : ℕ => Bool)
    ([0, 1].findM? fun x => query x) 1 := by
  intro h
  simp only [findM?_cons] at h
  have h1 := (IsCostBounded.liftBind_iff.mp h).2 false
  exact absurd (IsCostBounded.liftBind_iff.mp h1).1 (by decide)

example : ¬ QueriesSatisfy (spec := fun _ : ℕ => Bool) (fun q => q ≠ 1)
    ([0, 1].findM? fun x => query x) := by
  intro h
  simp only [findM?_cons] at h
  have h1 := (QueriesSatisfy.liftBind_iff.mp h).2 false
  exact (QueriesSatisfy.liftBind_iff.mp h1).1 rfl

example :
    [1, 2, 3].findM? (fun x : ℕ => if x = 2 then none else some false) = none ∧
    [1, 2, 3].findM? (fun x : ℕ => if x = 2 then none else some true) = some (some 1) := by
  simp [findM?_cons]

/-! ### `List.findSomeM?` oracle rules and `QueriesWith.Cost` -/

private def probe (x : ℕ) : OracleComp (fun _ : ℕ => ℕ) (Option ℕ) :=
  (fun y => if 0 < y then some (2 * y) else none) <$> query (spec := fun _ : ℕ => ℕ) x

private theorem queriesWith_probe (o : ℕ → ℕ) (x : ℕ) :
    queriesWith o (probe x) = [x] := by
  simp only [probe, queriesWith_map, queriesWith_query]

example :
    evalPure (fun n => if 3 ≤ n then n + 10 else 0) ([1, 2, 3, 4].findSomeM? probe) = some 26 ∧
    evalPure (fun _ => 0) ([1, 2].findSomeM? probe) = none := by
  simp only [evalPure_findSomeM?]
  decide

private theorem queriesWith_probe_zero (xs : List ℕ) :
    queriesWith (fun _ => 0) (xs.findSomeM? probe) = xs := by
  rw [queriesWith_findSomeM?_of_forall_eq_none]
  · simp only [queriesWith_probe, List.flatMap_singleton']
  · intro x _
    simp only [probe, evalPure_map, evalPure_query]
    rfl

example : ¬ IsQueryBounded ([0, 1].findSomeM? probe) 1 := by
  intro h
  have hle := IsCostBounded.sum_map_queriesWith_le (fun _ => 0) h
  rw [queriesWith_probe_zero [0, 1]] at hle
  revert hle
  decide

example :
    IsCostBounded (fun q => q + 1) ([2, 2].findSomeM? probe) (2 * 3) ∧
      ¬ IsCostBounded (fun q => q + 1) ([2, 2].findSomeM? probe) 5 := by
  refine ⟨?_, ?_⟩
  · have hstep : ∀ x ∈ ([2, 2] : List ℕ), IsCostBounded (fun q => q + 1) (probe x) 3 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query 2)
      · rcases List.mem_singleton.mp hx with rfl
        exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query 2)
    exact IsCostBounded.findSomeM? hstep
  · intro h
    have hle := IsCostBounded.sum_map_queriesWith_le (fun _ => 0) h
    rw [queriesWith_probe_zero [2, 2]] at hle
    revert hle
    decide

-- Early exit stops at `[1]` rather than concatenating all candidates.
example :
    queriesWith (fun n => if n = 1 then 5 else 0) ([1, 2, 3].findSomeM? probe) = [1] ∧
    queriesWith (fun n => if n = 1 then 5 else 0) ([1, 2, 3].findSomeM? probe) ≠
      ([1, 2, 3].flatMap fun x =>
        queriesWith (fun n => if n = 1 then 5 else 0) (probe x)) := by
  have hleft :
      queriesWith (fun n => if n = 1 then 5 else 0) ([1, 2, 3].findSomeM? probe) = [1] := by
    rw [queriesWith_findSomeM?_cons, queriesWith_probe]
    have h1 : (evalPure (fun n => if n = 1 then 5 else 0) (probe 1)).isSome = true := by
      simp only [probe, evalPure_map, evalPure_query]
      decide
    rw [h1]
    simp only [↓reduceIte, List.append_nil]
  refine ⟨hleft, ?_⟩
  rw [hleft]
  simp only [queriesWith_probe, List.flatMap_singleton']
  decide

example (o₂ : ℕ → Bool) :
    queriesWith
        (sumPure (spec₁ := fun _ : ℕ => ℕ) (spec₂ := fun _ : ℕ => Bool) (fun _ => 5) o₂)
        (liftLeft (spec₂ := fun _ : ℕ => Bool) ([1, 2].findSomeM? probe)) = [Sum.inl 1] := by
  rw [queriesWith_liftLeft, queriesWith_findSomeM?_cons, queriesWith_probe]
  have h1 : (evalPure (fun _ => 5) (probe 1)).isSome = true := by
    simp only [probe, evalPure_map, evalPure_query]
    decide
  rw [h1]
  simp only [↓reduceIte, List.append_nil]
  rfl

/-! ### Per-tag vector query budgets and stateful potential bounds -/

namespace QueryBoundedBy

open Cslib.ProbOracleComp (tagCost IsQueryBoundedBy isQueryBoundedBy_map_iff simulateState
  simulateState_query simulateState_isCostBounded_potential)
open scoped Cslib.ProbOracleComp

private inductive CounterQ | inc
private abbrev counterSpec : CounterQ → Type := fun _ => ℕ

private inductive TableQ | put (k v : ℕ) | get (k : ℕ)
private abbrev tableSpec : TableQ → Type
  | .put _ _ => Unit
  | .get _ => Option ℕ

private inductive OuterQ | store (k : ℕ) | peek (k : ℕ)
private abbrev outerSpec : OuterQ → Type := fun _ => Option ℕ

private def innerTag : CounterQ ⊕ TableQ → Bool := Sum.elim (fun _ => false) (fun _ => true)
private def outerTag : OuterQ → Bool | .store _ => false | .peek _ => true

private def wrapperHandler :
    (q : OuterQ) → StateT ℕ (ProbOracleComp (counterSpec ⊕ₒ tableSpec)) (outerSpec q)
  | .store k => do
    let _ ← StateT.lift (ProbOracleComp.query (spec := counterSpec ⊕ₒ tableSpec) (.inl .inc))
    let c ← StateT.lift (ProbOracleComp.query (spec := counterSpec ⊕ₒ tableSpec) (.inl .inc))
    let _ ← StateT.lift
      (ProbOracleComp.query (spec := counterSpec ⊕ₒ tableSpec) (.inr (.put k c)))
    let writes ← get
    set (writes + 1)
    return some c
  | .peek k =>
    StateT.lift (ProbOracleComp.query (spec := counterSpec ⊕ₒ tableSpec) (.inr (.get k)))

private def wrapperMatrix : Bool → Bool → ℕ
  | false, false => 2
  | false, true => 1
  | true, false => 0
  | true, true => 1

private def sampleClient : ProbOracleComp outerSpec (Option ℕ) := do
  let _ ← ProbOracleComp.query (.store 7)
  ProbOracleComp.query (.peek 7)

private theorem sampleClient_bounded : IsQueryBoundedBy outerTag (fun _ => 1) sampleClient := by
  simp [sampleClient, outerTag]

-- Tightness: dropping either channel budget to `0` fails on `sampleClient`.
example :
    ¬ IsQueryBoundedBy outerTag (fun b => if b then 1 else 0) sampleClient ∧
      ¬ IsQueryBoundedBy outerTag (fun b => if b then 0 else 1) sampleClient := by
  simp [sampleClient, outerTag]

-- Off-diagonal stateful matrix composition, `map`, scalar collapse, and weighted collapse.
example :
    let run := (simulateState wrapperHandler sampleClient).run 0
    IsQueryBoundedBy innerTag (fun _ => 2) (Prod.fst <$> run) ∧
      run.IsQueryBounded 4 ∧
      IsCostBounded (Sum.elim (fun _ => 0) (fun q => if innerTag q then 5 else 1)) run 12 := by
  intro run
  have hstep : ∀ q s,
      IsQueryBoundedBy innerTag (wrapperMatrix (outerTag q)) ((wrapperHandler q).run s) := by
    intro q s
    cases q <;> simp [wrapperHandler, outerTag, innerTag, wrapperMatrix]
  have hvec : IsQueryBoundedBy innerTag (fun _ => 2) run :=
    (sampleClient_bounded.simulateState wrapperHandler wrapperMatrix hstep 0).mono fun t => by
      cases t <;> simp [wrapperMatrix]
  refine ⟨(isQueryBoundedBy_map_iff ..).mpr hvec, by simpa using hvec.to_isQueryBounded, ?_⟩
  simpa using hvec.to_isCostBounded (fun b => if b then 5 else 1)

-- Cross-module scoped `grind` rules on `tagCost`.
example (q : ℕ ⊕ OuterQ) (t : Bool) (k : ℕ) :
    tagCost outerTag t q + 2 ≤ 3 ∧
      tagCost outerTag t (.inl k) = 0 ∧
      tagCost outerTag (outerTag (.store k)) (.inr (.store k)) = 1 := by
  grind

-- One-shot caching handler: non-unit cost `3` from `none`, `0` from `some v`, tight against `2`.
private def onceHandler (_ : Unit) : StateT (Option ℕ) (ProbOracleComp (fun _ : Unit => ℕ)) ℕ := do
  match ← get with
  | some v => return v
  | none =>
    let v ← StateT.lift (ProbOracleComp.query ())
    set (some v)
    return v

private theorem onceHandler_costBounded {α : Type} (A : ProbOracleComp (fun _ : Unit => ℕ) α)
    (s₀ : Option ℕ) :
    IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 3))
      ((simulateState onceHandler A).run s₀) (if s₀.isSome then 0 else 3) := by
  refine simulateState_isCostBounded_potential onceHandler (fun s => if s.isSome then 0 else 3)
    (fun _ s cont hcont => ?_) A s₀
  cases s with
  | some v => simpa [onceHandler] using hcont (v, some v)
  | none =>
    simp only [onceHandler, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact (IsCostBounded.liftBind_iff (q := Sum.inr ())).mpr
      ⟨le_rfl, fun v => (hcont (v, some v)).mono (by simp)⟩

example {α : Type} (A : ProbOracleComp (fun _ : Unit => ℕ) α) (v : ℕ) :
    IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 3))
      ((simulateState onceHandler A).run none) 3 ∧
    IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 3))
      ((simulateState onceHandler A).run (some v)) 0 ∧
    ¬ IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 3))
      ((simulateState onceHandler
        (ProbOracleComp.query (spec := fun _ : Unit => ℕ) ())).run none) 2 := by
  refine ⟨onceHandler_costBounded A none, onceHandler_costBounded A (some v), fun h => ?_⟩
  simp only [simulateState_query, onceHandler, StateT.run_bind, StateT.run_get, StateT.run_lift,
    StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at h
  have hle := ((IsCostBounded.liftBind_iff (q := Sum.inr ())).mp h).1
  simp at hle

end QueryBoundedBy

end CslibFrontierTests.OracleChannelDemand
