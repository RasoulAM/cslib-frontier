/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.AndDepth
public import CslibFrontier.Computability.Complexity.Problems.STCON
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Tactic.LogSpace

/-!
# Even OR gates alone can express directed reachability

Write one bit per vertex, initially marking just the source. In one round each vertex
keeps its mark and collects the marks of its incoming neighbors. On `s → a → t`, the
first round marks `a`, but not `t`: we read neighbors from the **start** of the round.
After `r` rounds a mark means reachability in at most `r` steps.

To do this with binary OR gates, scan the `n` possible predecessors one at a time.
Each scan writes a new block of `n` marks, so `n` rounds take `n³` gates. A missing
edge simply means OR'ing the current mark with itself. The graph determines the wiring;
no AND gates are needed to test for edges. The logspace reduction writes these gates
without computing the marks.

## Main results

* `Cslib.Complexity.MonotoneCircuitValue.stcon_logSpaceReducible_boundedAndDepth`:
  the same logspace reduction works for every bound, including zero.
* `Cslib.Complexity.MonotoneCircuitValue.logSpaceComplete_boundedAndDepth`: for each
  fixed `d` the restricted problem is `NL`-complete. Unrestricted monotone circuit
  value is `P`-complete; this comparison does not separate the two classes.

## References

This independent construction implements the breadth-first search recurrence
`Relation.RelatesWithinSteps.succ_iff` with binary OR gates and uses
`Cslib.Complexity.STCON.logSpaceHard` for directed reachability.
-/

public section

namespace Cslib.Complexity.MonotoneCircuitValue

open Circuits Turing.MultiTapeTM

variable (I : STCONInstance)

/-- Wire for vertex `v` after `r` rounds and the first `j` predecessors of the next round. -/
private def index (r j : ℕ) (v : Fin I.n) : ℕ := I.n * (I.n * r + j) + v

private def count : ℕ := I.n * (I.n * I.n)

/-- Gate `k` writes wire `n + k` and reads wire `k` (the previous mark). Its other
input is the old mark of the predecessor if the edge exists, and wire `k` otherwise. -/
private def other (k : ℕ) : ℕ :=
  let u := k / I.n % I.n
  if I.matrix.getD (u * I.n + k % I.n) false then I.n * (I.n * (k / I.n / I.n)) + u
  else k

private theorem other_lt (k : ℕ) : other I k < I.n + k := by
  have h := I.n_pos
  have hbase : I.n * (I.n * (k / I.n / I.n)) ≤ k :=
    (Nat.mul_le_mul_left I.n (Nat.mul_div_le _ _)).trans (Nat.mul_div_le _ _)
  have hu := Nat.mod_lt (k / I.n) h
  dsimp only [other]
  split <;> omega

private def line (k : Fin (count I)) : Line Monotone.signature I.n k.val where
  op := .or
  wires := ![Wire.ofNat k.val (Nat.lt_add_of_pos_left I.n_pos),
    Wire.ofNat (other I k.val) (other_lt I k.val)]

private def marks : MonotoneCircuitValueInstance where
  arity := I.n
  input v := decide (I.s = v)
  circuit := {
    program := Program.ofLines (line I)
    outputs := fun _ => Wire.ofNat (count I + I.t.val) (by
      rw [Nat.add_comm I.n]
      exact Nat.add_lt_add_left I.t.isLt _) }

private theorem marks_depth : (marks I).circuit.depthWith Monotone.andCost = 0 := by
  rw [Circuit.depthWith_eq_sup, Finset.univ_unique, Finset.sup_singleton]
  induction (marks I).circuit.outputs default using (marks I).circuit.program.wire_induction with
  | input => rfl
  | gate k ih =>
    rw [Program.wireDepthsWith_gateWire, Program.depthsWith_eq_depthWith_lines,
      Line.depthWith_eq_cost _ _ ih]
    change Monotone.andCost ((Program.ofLines (line I)).lines k).op = 0
    erw [Program.lines_ofLines (line I) k]
    rfl

private theorem marks_gate (k : Fin (count I)) :
    (marks I).trace (I.n + k.val) = ((marks I).trace k.val || (marks I).trace (other I k.val)) := by
  have ht (w : Wire I.n (count I)) :
      (Program.ofLines (line I)).trace Monotone.interpretation (fun v => decide (I.s = v)) w =
        (marks I).trace w.toNat := ((marks I).trace_toNat w).symm
  rw [← Wire.toNat_gate (n := I.n) k, ← ht, Program.trace_gate, Program.lines_ofLines]
  simp [Line.mapWires, line, ht]

private theorem other_index (r : ℕ) (u v : Fin I.n) :
    other I (index I r u.val v) = if I.adj u v then index I r 0 u else index I r u.val v := by
  simp [other, index, Nat.mul_add_div I.n_pos, Nat.div_eq_of_lt v.isLt,
    Nat.div_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt u.isLt,
    -List.getD_eq_getElem?_getD, I.getD_matrix]

private theorem index_lt {r : ℕ} (hr : r < I.n) (u v : Fin I.n) :
    index I r u.val v < count I := by
  have h : I.n * r + u.val < I.n * I.n := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left I.n hr)
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left u.isLt _
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left I.n h)
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_left v.isLt _

private theorem scan_step {r : ℕ} (hr : r < I.n) (u v : Fin I.n) :
    (marks I).trace (index I r (u.val + 1) v) = true ↔
      (marks I).trace (index I r u.val v) = true ∨
      (marks I).trace (index I r 0 u) = true ∧ I.Adj u v := by
  rw [show index I r (u.val + 1) v = I.n + index I r u.val v by
    simp only [index, ← Nat.add_assoc, Nat.mul_succ]
    omega]
  rw [marks_gate I ⟨_, index_lt I hr u v⟩, other_index]
  cases h : I.adj u v <;> simp [STCONInstance.Adj, h]

/-- A partial scan carries the old mark and has inspected exactly the predecessors below `j`. -/
private theorem scan {r : ℕ} (hr : r < I.n) (v : Fin I.n) {j : ℕ} (hj : j ≤ I.n) :
    (marks I).trace (index I r j v) = true ↔
      (marks I).trace (index I r 0 v) = true ∨
      ∃ u : Fin I.n, u.val < j ∧ (marks I).trace (index I r 0 u) = true ∧ I.Adj u v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [scan_step I hr ⟨j, hj⟩ v, ih (Nat.le_of_succ_le hj)]
    constructor
    · rintro ((h | ⟨u, hu, h⟩) | h)
      · exact .inl h
      · exact .inr ⟨u, Nat.lt_succ_of_lt hu, h⟩
      · exact .inr ⟨⟨j, hj⟩, Nat.lt_succ_self j, h⟩
    · rintro (h | ⟨u, hu, h⟩)
      · exact .inl (.inl h)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | he
      · exact .inl (.inr ⟨u, hlt, h⟩)
      · right
        rwa [show (⟨j, hj⟩ : Fin I.n) = u from Fin.ext he.symm]

private theorem round_iff {r : ℕ} (hr : r ≤ I.n) (v : Fin I.n) :
    (marks I).trace (index I r 0 v) = true ↔ Relation.RelatesWithinSteps I.Adj I.s v r := by
  induction r generalizing v with
  | zero =>
    have ht := (marks I).trace_toNat (.input v)
    simp only [index, Nat.mul_zero, zero_add, ← Wire.toNat_input (k := (marks I).circuit.size) v]
    erw [ht]
    simp [marks]
  | succ r ih =>
    rw [show index I (r + 1) 0 v = index I r I.n v by simp [index, Nat.mul_succ],
      scan I hr v le_rfl, Relation.RelatesWithinSteps.succ_iff]
    simp only [ih (Nat.le_of_succ_le hr), Fin.isLt, true_and, Relation.reflGen_iff]
    constructor
    · rintro (h | ⟨u, hu, huv⟩)
      · exact ⟨v, h, .inl rfl⟩
      · exact ⟨u, hu, .inr huv⟩
    · rintro ⟨u, hu, rfl | huv⟩
      · exact .inl hu
      · exact .inr ⟨u, hu, huv⟩

private theorem marks_output : ((marks I).circuit.outputs 0).toNat = count I + I.t.val :=
  Wire.toNat_ofNat (n := I.n) (k := count I) _ (by
    rw [Nat.add_comm I.n]
    exact Nat.add_lt_add_left I.t.isLt _)

private theorem marks_mem_iff (d : ℕ) : marks I ∈ boundedAndDepth d ↔ I ∈ STCON := by
  have ht := (marks I).trace_toNat ((marks I).circuit.outputs 0)
  rw [marks_output, show count I + I.t.val = index I I.n 0 I.t by rfl] at ht
  simp only [boundedAndDepth, Set.mem_ofPred_eq, marks_depth, Nat.zero_le, true_and, mem_STCON]
  rw [Relation.reflTransGen_iff_relatesWithinSteps (N := I.n) (by simp),
    ← round_iff I le_rfl, ht]
  rfl

/-! ### Writing the circuit

The loop counter is unary for `map_range`; the two wire numbers in each gate are
serialized in binary, as required by `encMonotoneCircuitValue`. -/

private theorem marks_gates : (marks I).gateList =
    (List.range (count I)).map fun k => (Boolean.Op.or, [k, other I k]) := by
  apply List.ext_getElem
  · rw [MonotoneCircuitValueInstance.gateList_length, List.length_map, List.length_range]
    rfl
  intro k hk _
  rw [MonotoneCircuitValueInstance.gateList_length] at hk
  rw [MonotoneCircuitValueInstance.getElem_gateList (marks I) ⟨k, hk⟩, List.getElem_map,
    List.getElem_range]
  dsimp only [marks] at hk ⊢
  rw [Program.lines_ofLines]
  refine Prod.ext rfl ?_
  simp [Line.mapWires, line, List.ofFn_succ]

private theorem marks_input : List.ofFn (marks I).input =
    (List.range I.n).map fun v => decide (I.s.val = v) := by
  apply List.ext_getElem
  · simp [marks]
  intro k _ _
  simp [marks, Fin.ext_iff]

open ComputableInLogSpace

private theorem other_logSpace :
    ComputableInLogSpace (fun q : STCONInstance × ℕ => other q.1 q.2)
      (encProd encSTCON encUnary) encUnary := by
  have hbit : ComputableInLogSpace (fun q : STCONInstance × ℕ =>
      (q.1.matrix.drop (q.2 / q.1.n % q.1.n * q.1.n + q.2 % q.1.n)).headD false)
      (encProd encSTCON encUnary) encBool := by logspace
  simp only [other, List.getD_eq_getElem?_getD, ← List.head?_drop, ← List.headD_eq_head?_getD]
  exact ite hbit (by logspace) (by logspace)

private theorem marks_logSpace :
    ComputableInLogSpace marks encSTCON encMonotoneCircuitValue := by
  have hn : ComputableInLogSpace STCONInstance.n encSTCON encUnary := by logspace
  have hc : ComputableInLogSpace count encSTCON encUnary := by logspace [count]
  have hg : ComputableInLogSpace (fun q : STCONInstance × ℕ =>
      (Boolean.Op.or, [q.2, other q.1 q.2])) (encProd encSTCON encUnary) Boolean.encGate :=
    pair (.const Boolean.Op.or) (listCons (unaryToBinary (snd _ _))
      (listSingleton.comp' other_logSpace.unaryToBinary))
  have ho : ComputableInLogSpace (fun I : STCONInstance => [count I + I.t.val])
      encSTCON (encList encNat) :=
    listSingleton.comp' (unaryToBinary (unaryAdd hc (by logspace)))
  have hi : ComputableInLogSpace (fun q : STCONInstance × ℕ => decide (q.1.s.val = q.2))
      (encProd encSTCON encUnary) encBool := by logspace
  refine (pair (pair hn (pair (hc.map_range hg) ho)) (hn.mapToBits_range hi)).congr fun I => ?_
  change encProd (encProd encUnary Boolean.encCode) encBits
    ((I.n, (marks I).gateList, List.ofFn fun j => ((marks I).circuit.outputs j).toNat),
      List.ofFn (marks I).input) = _
  rw [marks_gates, marks_input, List.ofFn_succ, List.ofFn_zero, marks_output]

/-- Directed reachability reduces in logspace to the fixed-bound problem. The same
OR-only construction works for all `d`, including zero. -/
theorem stcon_logSpaceReducible_boundedAndDepth (d : ℕ) :
    LogSpaceReducible encSTCON encMonotoneCircuitValue STCON (boundedAndDepth d) :=
  ⟨marks, marks_logSpace, fun I => (marks_mem_iff I d).symm⟩

/-- **Monotone circuit value at each fixed AND-depth bound is NL-complete** under
deterministic logspace many-one reductions, with no bound on the number of OR gates. -/
theorem logSpaceComplete_boundedAndDepth (d : ℕ) :
    LogSpaceComplete NL encMonotoneCircuitValue (boundedAndDepth d) :=
  ⟨boundedAndDepth_mem_NL d,
    STCON.logSpaceHard.trans (stcon_logSpaceReducible_boundedAndDepth d)⟩

end Cslib.Complexity.MonotoneCircuitValue
