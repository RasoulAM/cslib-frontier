/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelCHL
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelOpen
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Principal STLC inference in O((D + 1) log(N + 2)) CREW steps

Here *D* is the least possible maximum arrow depth over every occurrence,
binder and instantiated enclosing type. In particular the bound uses
`principalDepth` or `openPrincipalDepth`, and counts even unused binders.
The program receives no bound on depth. Its output is a shared graph.
One substitution at its unknowns gives all types in a joint assignment.

* `closed` applies to every placement of the rows of a closed term.
  `closed_time` gives the unpadded `O(D log N)` bound.
  `closed_term` supplies such a placement with one row per occurrence.
* `of_context` handles a fragment with an enclosing type graph, including
  unknowns shared between entries. `open_time_of_pos` gives the unpadded
  bound at positive depth. `compact` counts the unshared input.
* `compact_named` starts with a named term and its declared variables.
  Its depth is measured after closing the names with `closeStack`.
  `compact_free` infers a type for each free name when no context is supplied.

One execution gives the decision, successful readback and all costs. On
success, peeling first finishes at wave `D + 1`. On untypable inputs the
time bound uses the graph size in place of depth.

All bounds are for validated, resolved input arrays.
They include compilation of the rows, saturation, cycle testing and, for
open inputs, atom checking. They exclude parsing, resolution, constructing
and validating the input, program generation and storage, caller metadata
and expansion of the shared result into trees.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph.CHL

open PRAM Untyped TermRewriting.RankedTermGraph.Parallel

variable {n k N : ℕ} {Var Base F : Type*} [DecidableEq Var]
  {rows : Fin n → ScopedRow n} {r : Fin n} {t : Term Var}

/-- Resource bounds and the output on every valid encoding of a closed term. -/
structure InfersClosed (Base : Type*) (src : ResolvedLayout rows [] r t) : Prop where
  /-- The size parameter is the number of source nodes. -/
  size : n = t.nodeCount
  /-- Processor count, including lanes idle in some stages. -/
  processors : workers n ≤ 300 * Nat.clog 2 (n + 2) * (n + 1)
  /-- Shared memory in words. -/
  memory : shared n ≤ 1861 * Nat.clog 2 (n + 2) * (n + 1)
  /-- Word width in bits. -/
  width : bits n ≤ 9 * Nat.clog 2 (n + 2)
  /-- The row representation fits. -/
  encoded : ∃ input : Memory (shared n) (bits n),
    (closedSolver n).layout.compiler.Encodes input rows
  /-- Every encoding terminates. At finite depth the same run gives principal
  types at all slots and meets the depth-sensitive time bound. -/
  run : let solver := closedSolver n
    let L := Nat.clog 2 (n + 2)
    ∀ input : Memory (shared n) (bits n), solver.layout.compiler.Encodes input rows →
      ∃ out, solver.program.run .crew input = some out ∧
        Set.EqOn out.memory input (callerCells n (shared n)) ∧
        out.usage.time ≤ (3 * n + 1) * (1284592 * L) ∧
        out.usage.work ≤ workers n * out.usage.time ∧
        out.usage.liveWords ≤ 3653 * L * (n + 1) ∧
        (solver.layout.Accepts out.memory ↔ principalDepth t < ⊤) ∧
        ∀ D : ℕ, principalDepth t = D →
          out.usage.time ≤ (D + 1) * (1284592 * L) ∧
          InferenceResult solver.layout Base rows out.memory (D + 1) ∧
          let graph := decodeBinaryGraph solver.layout.finish.peel.binary out.memory
            (TypeSymbol.arrow (Base := Base))
          ∃ (labels : Fin (3 * n) → Fin (3 * n)) (dag : WellFounded graph.Child),
            let ty := fun p => typeTermEquiv.symm (graph.readback dag (labels (port p)))
            solver.layout.finish.round.graph.components.ReadsFlatLabels out.memory labels ∧
            IsPrincipalAssignment ([] : List (Ty (Base ⊕ Empty))) t [] (ty ∘ src.ports)

/-- Every permutation of the rows is allowed. -/
theorem closed (Base : Type*) (src : ResolvedLayout rows [] r t)
    (covers : src.preorder.Perm (List.finRange n)) : InfersClosed Base src := by
  let solver := closedSolver n
  have size := covers.length_eq
  rw [List.length_finRange, src.preorder_length] at size
  refine ⟨size.symm, workers_le le_rfl, shared_le le_rfl, bits_le le_rfl,
    ⟨_, solver.layout.compiler.encodes_input rows ⟨0, Nat.two_pow_pos _⟩ solver.width⟩, ?_⟩
  dsimp only
  intro input valid
  obtain ⟨out, ran, frame, cost, answer, _⟩ := solver.spec src covers input valid Base
  have work := (Program.work_bounds ran).2
  have := solver.capacity
  rw [max_eq_right (show 1 ≤ workers n by omega)] at work
  have space := (Nat.add_le_add_left (Nat.mul_le_mul_right (n + 1)
    (le_max_left solver.spaceFactor 48)) (shared n)).trans (live_le (n := n) le_rfl)
  refine ⟨out, ran, solver.caller_frame (scratch n) frame, ?_, work, cost.2.2.trans space,
    answer, fun D depth => ?_⟩
  · simpa only [solver, ClosedSolver.limit, closedSolver, pow_one] using cost.1
  obtain ⟨other, ran', _, fast, ok, read⟩ :=
    solver.of_principalDepth src covers input valid Base depth
  obtain rfl : other = out := Option.some.inj (ran'.symm.trans ran)
  refine ⟨?_, read, read.joint_readback src covers ok⟩
  simpa only [solver, ClosedSolver.limit, closedSolver, pow_one] using fast.1

omit [DecidableEq Var] in
private theorem one_lt_rows {scope : List (Fin n)} (src : ResolvedLayout rows scope r t)
    (c : ℕ) (empty : c = 0 → scope = []) : 1 < t.nodeCount + c := by
  have pos (u : Term Var) : 0 < u.nodeCount := by cases u <;> simp [Term.nodeCount]
  by_cases zero : c = 0
  · rw [zero, Nat.add_zero]
    obtain rfl := empty zero
    cases src with
    | bound look => simp at look
    | abs => exact Nat.succ_lt_succ (pos _)
    | app => exact Nat.succ_lt_succ (Nat.add_pos_left (pos _) _)
  have := pos t
  omega

private theorem time_of_pos {D c time : ℕ}
    (bound : time ≤ (D + 1) * (c * Nat.clog 2 (N + 2))) (pos : 0 < D) (large : 1 < N) :
    time ≤ 4 * c * D * Nat.clog 2 N := by
  have log : Nat.clog 2 (N + 2) ≤ 2 * Nat.clog 2 N :=
    Nat.clog_two_le_two_mul_of_le_two_mul (by omega) large
  refine bound.trans ?_
  calc
    _ ≤ 2 * D * (c * (2 * Nat.clog 2 N)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ log)
    _ = _ := by rw [show 4 = 2 * 2 by rfl]; ac_rfl

omit [DecidableEq Var] in
/-- For closed terms neither factor needs padding. The depth is positive
and an empty scope rules out a single variable as the entire term. -/
theorem closed_time (src : ResolvedLayout rows [] r t)
    (covers : src.preorder.Perm (List.finRange n))
    {input : Memory (shared n) (bits n)}
    (valid : (closedSolver n).layout.compiler.Encodes input rows)
    {out : Result (shared n) (bits n)} (ran : (closedSolver n).program.run .crew input = some out)
    {D : ℕ} (depth : principalDepth t = D) :
    out.usage.time ≤ 5138368 * D * Nat.clog 2 n := by
  classical
  have spec := closed Unit src covers
  obtain ⟨other, eq, _, _, _, _, _, good⟩ := spec.run input valid
  obtain rfl : other = out := Option.some.inj (eq.symm.trans ran)
  have pos : 1 ≤ D := ENat.natCast_le_natCast.mp (by
    rw [← depth]
    exact one_le_principalDepth t)
  apply time_of_pos (good D depth).1 pos
  rw [spec.size]
  exact one_lt_rows src 0 (fun _ => rfl)

/-- The canonical row-major encoding exists for every closed, locally
closed term. Resolution is outside the measured execution. -/
theorem closed_term (Base : Type*) (free : t.fv = ∅) (lc : t.LcAt 0) :
    ∃ (rows : Fin t.nodeCount → ScopedRow t.nodeCount) (r : Fin t.nodeCount)
      (src : ResolvedLayout rows [] r t),
      src.preorder = List.finRange t.nodeCount ∧ InfersClosed Base src := by
  obtain ⟨_, _, src, _, pre, _⟩ :=
    ResolvedLayout.resolve_spec (scope := []) free lc (List.finRange t.nodeCount)
      (List.nodup_finRange _) List.length_finRange (fun i => .bound i)
  exact ⟨_, _, src, pre, closed Base src (List.Perm.of_eq pre)⟩

variable {Δ : List (Ty (Base ⊕ F))} {names : Fin k ↪ Base} {scope : List (Fin n)}
  {src : ResolvedLayout rows scope r t}

/-- The decision, joint principal assignment and resources on an open
layout of at most `N` rows. The span consists of `D + 1` logarithmic terms
and one final logarithmic term for rigid atom checking. -/
abbrev InfersOpen (ctx : ContextLayout src names Δ) (N : ℕ) :=
  OpenSolver.Infers ctx (openSolver n) N (a := 1284592) (b := 26142)
    (lanes := 300 * Nat.clog 2 (N + 2)) (shared := 1861 * Nat.clog 2 (N + 2))
    (live := 3653 * Nat.clog 2 (N + 2)) (width := 9 * Nat.clog 2 (N + 2))

/-- Measure at the physical size or any upper bound such as the unshared input size. -/
theorem of_context (ctx : ContextLayout src names Δ) (size : n ≤ N) : InfersOpen ctx N :=
  OpenSolver.measured ctx (openSolver n) size (workers_le size) (shared_le size)
    (live_le size) (bits_le size)

section
variable (ctx : ContextLayout src names Δ) (size : n ≤ N)
  {input : Memory (shared n) (bits n)}
  (valid : (closedSolver n).layout.compiler.Encodes input rows)
  {out : Result (shared n) (bits n)}
  (ran : ((openSolver n).program ctx.fit).run .crew input = some out)
  {D : ℕ} (depth : openPrincipalDepth Δ t = D)
include size valid ran depth

/-- The final publication fits in the same time order even when `D = 0`. -/
theorem open_time :
    out.usage.time ≤ (D + 1) * (1310734 * Nat.clog 2 (N + 2)) := by
  obtain ⟨other, eq, _, _, _, _, good⟩ := (of_context ctx size).run input valid
  obtain rfl : other = out := Option.some.inj (eq.symm.trans ran)
  refine (good D depth).1.trans ?_
  have lo := Nat.le_mul_of_pos_left (26142 * Nat.clog 2 (N + 2)) (Nat.succ_pos D)
  simp only [OpenSolver.span, pow_one, Nat.mul_left_comm (D + 1)] at lo ⊢
  omega

/-- At positive depth the open program also takes `O(D log N)` steps.
A single variable still needs at least one row for its enclosing type. -/
theorem open_time_of_pos (pos : 0 < D) :
    out.usage.time ≤ 5242936 * D * Nat.clog 2 N := by
  apply time_of_pos (open_time ctx size valid ran depth) pos
  apply lt_of_lt_of_le _ size
  rw [ctx.row_count]
  apply one_lt_rows src
  intro zero
  rw [← ctx.owners]
  cases ctx.roots with
  | nil => rfl
  | cons i _ => have := i.isLt; omega

end

/-- A bounded layout and the full guarantee for every encoding on it. -/
@[expose] def Compact (Δ : List (Ty (Base ⊕ F))) (t : Term Var) (N : ℕ) : Prop :=
  ∃ (n k : ℕ) (rows : Fin n → ScopedRow n) (scope : List (Fin n))
    (r : Fin n) (names : Fin k ↪ Base) (src : ResolvedLayout rows scope r t)
    (ctx : ContextLayout src names Δ), n ≤ N ∧ InfersOpen ctx N

/-- For a well-scoped fragment, count all syntax nodes and all unshared
nodes of every enclosing type. -/
theorem compact (free : t.fv = ∅) (lc : t.LcAt Δ.length) :
    Compact Δ t (openInputSize Δ t) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨ctx⟩, size⟩ := ContextLayout.exists_layout Δ free lc
  exact ⟨_, _, _, _, _, _, _, ctx, size, of_context ctx size⟩

/-- Resolve names to enclosing roots. Opening the fragment recovers the original syntax.
For a well-formed context, `IsPrincipalAssignment.typing_iff` identifies the ordinary
named typings of every instance from this same readback. -/
theorem compact_named [HasFresh Var] {Γ : Context Var (Ty (Base ⊕ F))}
    (lc : t.LC) (declared : t.fv ⊆ Γ.dom) :
    let s := closeStack 0 Γ.keys t
    openStack 0 Γ.keys s = t ∧ Compact (stackOf Γ) s (openInputSize (stackOf Γ) t) := by
  obtain ⟨back, _, _, _, _, _, _, _, ⟨ctx⟩, size⟩ :=
    ContextLayout.exists_named_layout (Γ := Γ) lc declared
  exact ⟨back, _, _, _, _, _, _, _, ctx, size, of_context ctx size⟩

private theorem free_count (t : Term Var) : t.fv.card ≤ t.nodeCount := by
  induction t with
  | bvar | fvar => simp [Term.nodeCount]
  | abs t ih => exact ih.trans (Nat.le_succ _)
  | app a b ha hb =>
    exact (Finset.card_union_le a.fv b.fv).trans ((Nat.add_le_add ha hb).trans (Nat.le_succ _))

/-- With no prescribed context, give each distinct free name one flexible
unknown shared by all its occurrences. The resulting context is well formed.
The size parameter for the same joint inference bound is now twice the
number of syntax nodes, including the cost of the additional type rows. -/
theorem compact_free [HasFresh Var] (Base : Type*) (lc : t.LC) :
    let Γ : Context Var (Ty (Base ⊕ Var)) := t.fv.toList.map fun x => ⟨x, .base (.inr x)⟩
    let s := closeStack 0 Γ.keys t
    HasWellFormed.wf Γ ∧ Γ.dom = t.fv ∧ openStack 0 Γ.keys s = t ∧
      Compact (stackOf Γ) s (2 * t.nodeCount) := by
  intro Γ s
  have keys : Γ.keys = t.fv.toList := by simp [Γ, List.keys, Function.comp_def]
  have declared : Γ.dom = t.fv := by simp [keys]
  have size : openInputSize (stackOf Γ) t ≤ 2 * t.nodeCount := by
    have := free_count t
    simp only [openInputSize, stackOf, Γ, List.map_map, Function.comp_def,
      List.flatMap_map, List.length_flatMap, Ty.subtrees, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate_nat, Finset.length_toList]
    omega
  obtain ⟨back, _, _, _, _, _, _, _, ⟨ctx⟩, small⟩ :=
    ContextLayout.exists_named_layout (Γ := Γ) lc declared.ge
  refine ⟨?_, declared, back, _, _, _, _, _, _, _, ctx, small.trans size,
    of_context ctx (small.trans size)⟩
  change Γ.keys.Nodup
  rw [keys]
  exact t.fv.nodup_toList

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph.CHL
