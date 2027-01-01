/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import CslibFrontier.Computability.Circuit.Cyclic
import CslibFrontier.Computability.Circuit.Boolean.Unbounded
import CslibFrontier.Foundations.Relation.TopologicalOrder

/-!
# Evaluating acyclic circuits in arbitrary gate numbering

Gate numbers need not reflect dependencies. Follow each gate's wires back to its suppliers.
In this graph a topological order lists users first, so its reverse, the DFS finishing order,
visits each gate after all the gates it reads. A single pass then solves all the equations,
even for operations such as negation that need not be monotone.

## Main definitions

* `Cslib.Circuits.CyclicCircuit.suppliers`: gate dependencies in argument order.
* `Cslib.Circuits.CyclicCircuit.sweep`: update the gate table in the supplied order.

## Main results

* `Cslib.Circuits.CyclicCircuit.eq_sweep_iff`: a supplier-first sweep from any initial table
  gives exactly the table satisfying the gate equations.
* `Cslib.Circuits.CyclicCircuit.existsUnique_of_acyclic`: acyclicity alone suffices for a
  unique solution.
* `Cslib.Circuits.Circuit.sweep_toCyclic`: a sweep in program order recovers ordinary evaluation.

## References

This direct argument gives the semantics needed for [Immerman, *Descriptive Complexity*,
Exercise 2.28, p. 47][Immerman1999], not a word-RAM running-time bound.
-/

public section

namespace Cslib.Circuits

open Cslib.Algorithms.Lean.DFS
open scoped List

variable {σ : Signature} {U : Type*} {n m : ℕ}

namespace CyclicCircuit

variable (c : CyclicCircuit σ n m)

/-- Gates read by `i`, retaining argument order and repetitions but omitting external inputs. -/
@[expose] def suppliers (i : Fin c.size) : List (Fin c.size) :=
  (List.ofFn (c.lines i).wires).filterMap (Wire.elim (fun _ => none) some)

/-- An edge from `i` to `j` records a wire from gate `j` into gate `i`. -/
theorem mem_suppliers {i j : Fin c.size} :
    j ∈ c.suppliers i ↔ ∃ a, (c.lines i).wires a = .gate j := by
  unfold suppliers
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := List.mem_filterMap.mp h
    cases w with
    | input => cases he
    | gate k =>
      obtain rfl : k = j := Option.some.inj he
      exact List.mem_ofFn.mp hw
  · rintro ⟨a, ha⟩
    exact List.mem_filterMap.mpr ⟨.gate j, List.mem_ofFn.mpr ⟨a, ha⟩, rfl⟩

variable (I : Interpretation σ U) (input : Fin n → U)

/-- Visit `order` from left to right. At each visit recompute just that gate, using the
current table for gate arguments and `input` for external arguments. -/
@[expose] def sweep (order : List (Fin c.size)) (initial : Fin c.size → U) : Fin c.size → U :=
  order.foldl (fun t i => Function.update t i ((c.lines i).eval I input t)) initial

/-- In any order listing each supplier before its users, the sweep from an arbitrary initial
table computes precisely the solution of all gate equations. -/
theorem eq_sweep_iff {order : List (Fin c.size)}
    (horder : IsTopologicalOrder c.suppliers order.reverse) (initial values : Fin c.size → U) :
    values = c.sweep I input order initial ↔
      ∀ i, (c.lines i).eval I input values = values i := by
  -- Each suffix of the user-first order still contains every supplier of its gates.
  have suffix (l : List (Fin c.size)) (hn : l.Nodup)
      (h : ∀ i ∈ l, ∀ j ∈ c.suppliers i, [i, j] <+ l) :
      (∀ i ∈ l, values i = c.sweep I input l.reverse initial i) ↔
        ∀ i ∈ l, (c.lines i).eval I input values = values i := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
      have ne (j) (hj : j ∈ l) : j ≠ i := fun e => hi (e ▸ hj)
      have tail := ih hn fun j hj k hk =>
        List.Sublist.of_cons_of_ne (ne j hj) (h j (List.mem_cons_of_mem _ hj) k hk)
      have ready (j) (hj : j ∈ c.suppliers i) : j ∈ l :=
        List.singleton_sublist.mp (List.cons_sublist_cons.mp (h i List.mem_cons_self j hj))
      let t := c.sweep I input l.reverse initial
      have step : c.sweep I input (i :: l).reverse initial =
          Function.update t i ((c.lines i).eval I input t) := by
        simp only [sweep, t, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have read (heq : ∀ j ∈ l, values j = t j) :
          (c.lines i).eval I input values = (c.lines i).eval I input t := by
        unfold Line.eval
        congr 1
        funext a
        simp only [Function.comp_apply]
        cases hw : (c.lines i).wires a with
        | input => rfl
        | gate j => exact heq j (ready j (c.mem_suppliers.mpr ⟨a, hw⟩))
      rw [step, List.forall_mem_cons, List.forall_mem_cons, Function.update_self]
      constructor
      · rintro ⟨hg, hl⟩
        have heq : ∀ j ∈ l, values j = t j := fun j hj =>
          (hl j hj).trans (Function.update_of_ne (ne j hj) _ _)
        exact ⟨(read heq).trans hg.symm, tail.mp heq⟩
      · rintro ⟨hg, hl⟩
        have heq := tail.mpr hl
        exact ⟨hg.symm.trans (read heq), fun j hj =>
          (heq j hj).trans (Function.update_of_ne (ne j hj) _ _).symm⟩
  simpa only [List.reverse_reverse, horder.mem, forall_true_left, funext_iff] using
    suffix order.reverse horder.nodup (fun i _ => horder.sublist i)

/-- On an acyclic dependency graph, the gate equations have exactly one solution for every
interpretation and input, without any order or monotonicity assumption on the carrier. -/
theorem existsUnique_of_acyclic (h : Relation.Acyclic (Edge c.suppliers)) :
    ∃! values : Fin c.size → U, ∀ i, (c.lines i).eval I input values = values i := by
  -- If there is a gate, a gate with no suppliers gives a starting value even with no inputs.
  have start : Nonempty (Fin c.size → U) := by
    apply Classical.nonempty_pi.mpr
    intro i
    obtain ⟨g, -, hg⟩ := Cslib.ForMathlib.Relation.Acyclic.exists_maximal_mem h
      (show (Finset.univ : Finset (Fin c.size)).Nonempty from ⟨i, Finset.mem_univ _⟩)
    refine ⟨I (c.lines g).op fun a => ?_⟩
    cases hw : (c.lines g).wires a with
    | input j => exact input j
    | gate j => exact (hg j (Finset.mem_univ _) (.single (c.mem_suppliers.mpr ⟨a, hw⟩))).elim
  obtain ⟨initial⟩ := start
  let order := (topologicalSort c.suppliers (List.finRange c.size)).reverse
  have ho : IsTopologicalOrder c.suppliers order.reverse := by
    simp only [order, List.reverse_reverse]
    exact (isTopologicalOrder_topologicalSort_iff List.mem_finRange).mpr h
  exact ⟨c.sweep I input order initial, (c.eq_sweep_iff I input ho initial _).mp rfl,
    fun values => (c.eq_sweep_iff I input ho initial values).mpr⟩

end CyclicCircuit

/-- Sweeping the equations of a native circuit in numerical order gives all its ordinary
gate values, regardless of the initial contents of the table. -/
theorem Circuit.sweep_toCyclic (c : Circuit σ n m) (I : Interpretation σ U)
    (input : Fin n → U) (initial : Fin c.size → U) :
    c.toCyclic.sweep I input (List.finRange c.size) initial = c.program.eval I input := by
  have ho : IsTopologicalOrder c.toCyclic.suppliers (List.finRange c.size).reverse := by
    refine ⟨List.nodup_reverse.mpr (List.nodup_finRange _),
      fun i => List.mem_reverse.mpr (List.mem_finRange i), ?_⟩
    intro i j hij
    obtain ⟨a, ha⟩ := c.toCyclic.mem_suppliers.mp hij
    have hp : [j, i].Pairwise (· < ·) :=
      List.pairwise_pair.mpr (c.program.lt_of_lines_wires_eq_gate i a j ha)
    have sub : [j, i] <+ List.finRange c.size :=
      List.sublist_of_subperm_of_pairwise
        (List.subperm_of_subset hp.nodup fun k _ => List.mem_finRange k) hp
        (List.pairwise_lt_finRange _)
    exact sub.reverse
  exact ((c.toCyclic.eq_sweep_iff I input ho initial _).mpr (c.program.lines_eval I input)).symm

private example (c : Circuit σ n m) (I : Interpretation σ U) (input : Fin n → U)
    (initial : Fin c.size → U) :
    Wire.elim input (c.toCyclic.sweep I input (List.finRange c.size) initial) ∘
      c.toCyclic.outputs = c.eval I input := by
  rw [Circuit.sweep_toCyclic]
  rfl

open Boolean.Unbounded

-- Gate 3 supplies both the negation and the disjunction. The two leaves are assigned bits.
private abbrev scrambled : CyclicCircuit signature 0 1 where
  size := 5
  lines
    | 0 => ⟨.and 2, fun a => if a = 0 then .gate 1 else .gate 2⟩
    | 1 => ⟨.not, fun _ => .gate 3⟩
    | 2 => ⟨.or 2, fun a => if a = 0 then .gate 3 else .gate 4⟩
    | 3 => ⟨.or 0, Fin.elim0⟩
    | 4 => ⟨.and 0, Fin.elim0⟩
  outputs _ := .gate 0

private example :
    let order : List (Fin 5) := [3, 1, 4, 2, 0]
    let read := fun l => Wire.elim Fin.elim0 (scrambled.sweep interpretation Fin.elim0 l
      (fun _ => false)) (scrambled.outputs 0)
    IsTopologicalOrder scrambled.suppliers order.reverse ∧
      (topologicalSort scrambled.suppliers (List.finRange 5)).reverse = order ∧
      read order = true ∧ read (List.finRange 5) = false := by
  exact ⟨⟨by decide, by decide, by decide⟩, by decide +kernel⟩

end Cslib.Circuits
