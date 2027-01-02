/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.ReachabilityClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Tactic.LogSpace

/-!
# Monotone circuit value at fixed AND-depth

Ask two questions about a circuit made of AND, OR and constants: is the output true,
and does every path to that output contain at most `d` AND gates? For example,
`true OR (true AND false)` is true, but it fails the second test at `d = 0`.

An OR gate needs just one true input. Follow such choices backwards until we reach a
true leaf or an AND gate. Only the latter costs a level: both inputs must pass the test
with one less level available. Each stretch of OR gates is a reachability problem, even
when the stretch is much longer than the AND-depth bound.

There is a second question. Did *any* path exceed the bound, perhaps on the side of an
OR we did not choose? The same search answers it, now accepting at an AND with no budget
left and otherwise following either child. Closure under complement lets us reject these
instances. The input contains no certificate of its depth. The bound is fixed before
the machine is chosen, so the proof needs only finitely many applications of closure
under reachability, intersection and union.

## Main definitions

* `Cslib.Complexity.MonotoneCircuitValue.boundedAndDepth`: the language requiring both
  tests, using the same input and encoding as unrestricted monotone circuit value.

## Main results

* `Cslib.Complexity.MonotoneCircuitValue.boundedAndDepth_mem_NL`: for every fixed bound,
  the depth test and evaluation together are in `NL` on the ordinary circuit encoding.

## References

This is an independent formulation using `Cslib.Complexity.reflTransGen_mem_NL` for
each search and the Immerman–Szelepcsényi theorem (`Cslib.Complexity.compl_mem_NL`)
for the depth test.
-/

public section

namespace Cslib.Complexity.MonotoneCircuitValue

open Circuits MonotoneCircuitValueInstance Turing.MultiTapeTM

/-- True monotone circuits with at most `d` AND gates on every path to the output.
Gates not feeding the output contribute nothing. The bound is not part of the input. -/
@[expose] def boundedAndDepth (d : ℕ) : Set MonotoneCircuitValueInstance :=
  {x | x.circuit.depthWith Monotone.andCost ≤ d ∧ x ∈ MonotoneCircuitValue}

variable (x : MonotoneCircuitValueInstance)

private def wireCount : ℕ := x.arity + x.circuit.size

/-- Treat an input as a constant so that all terminal tests use the same gate format. -/
private def row (i : ℕ) : Boolean.Op × List ℕ :=
  if i < x.arity then (.const ((List.ofFn x.input)[i]?.getD false), [])
  else x.gateList[i - x.arity]?.getD (.const false, [])

private theorem row_input (i : Fin x.arity) :
    row x i.val = (.const (x.input i), []) := by
  simp [row, i.isLt]

private theorem row_gate (k : Fin x.circuit.size) :
    row x (x.arity + k.val) = (Monotone.toDeMorgan (x.circuit.program.lines k).op,
      List.ofFn fun a => ((x.circuit.program.lines k).wires a).toNat) := by
  have h : k.val < x.gateList.length := by simpa only [gateList_length] using k.isLt
  simp [row, List.getElem?_eq_getElem h, getElem_gateList]

private def child (i j : ℕ) : ℕ := (row x i).2.getD j 0

private theorem child_le (i j : ℕ) : child x i j ≤ wireCount x := by
  by_cases hi : i < x.arity
  · simp [child, row, hi]
  by_cases hk : i - x.arity < x.circuit.size
  · let k : Fin x.circuit.size := ⟨i - x.arity, hk⟩
    rw [show i = x.arity + k.val by
      dsimp [k]
      omega, child, row_gate]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split
    · exact (Wire.toNat_lt _).le
    · exact Nat.zero_le _
  · have hn : x.gateList.length ≤ i - x.arity := by
      rw [gateList_length]
      omega
    simp [child, row, hi, List.getElem?_eq_none hn]

/-- Add a sink numbered `wireCount x` to the OR edges, reachable in one step from each
wire satisfying `stop`. The same graph construction serves both searches. -/
private def seek (stop : ℕ → Prop) (i : ℕ) : Prop :=
  i < wireCount x + 1 ∧ wireCount x < wireCount x + 1 ∧
    Relation.ReflTransGen (fun u v => u < wireCount x + 1 ∧ v < wireCount x + 1 ∧
      ((row x u).1 = .or ∧ (v = child x u 0 ∨ v = child x u 1) ∨
        v = wireCount x ∧ stop u)) i (wireCount x)

private theorem seek_iff (stop : ℕ → Prop) {i : ℕ} (hi : i < wireCount x) :
    seek x stop i ↔ ((row x i).1 = .or ∧
      (seek x stop (child x i 0) ∨ seek x stop (child x i 1))) ∨ stop i := by
  constructor
  · rintro ⟨_, ht, h⟩
    rcases h.cases_head with he | ⟨v, ⟨_, hv, hedge⟩, path⟩
    · exact (hi.ne he).elim
    rcases hedge with ⟨hop, rfl | rfl⟩ | ⟨_, hs⟩
    · exact .inl ⟨hop, .inl ⟨hv, ht, path⟩⟩
    · exact .inl ⟨hop, .inr ⟨hv, ht, path⟩⟩
    · exact .inr hs
  · refine fun h => ⟨by omega, by omega, ?_⟩
    rcases h with ⟨hop, ⟨hv, _, path⟩ | ⟨hv, _, path⟩⟩ | hs
    · exact path.head ⟨by omega, hv, .inl ⟨hop, .inl rfl⟩⟩
    · exact path.head ⟨by omega, hv, .inl ⟨hop, .inr rfl⟩⟩
    · exact .single ⟨by omega, by omega, .inr ⟨rfl, hs⟩⟩

private def stop (overflow : Bool) (next : ℕ → Prop) (i : ℕ) : Prop :=
  (overflow = false ∧ (row x i).1 = .const true) ∨
    (row x i).1 = .and ∧
      if overflow then next (child x i 0) ∨ next (child x i 1)
      else next (child x i 0) ∧ next (child x i 1)

/-- With no levels left, an AND witnesses overflow and cannot certify truth. -/
private def search (overflow : Bool) : ℕ → ℕ → Prop
  | 0 => seek x (stop x overflow fun _ => overflow = true)
  | d + 1 => seek x (stop x overflow (search overflow d))

private theorem search_step (overflow : Bool) (d : ℕ) {i : ℕ} (hi : i < wireCount x) :
    search x overflow d i ↔
      ((row x i).1 = .or ∧
        (search x overflow d (child x i 0) ∨ search x overflow d (child x i 1))) ∨
      stop x overflow (match d with
        | 0 => fun _ => overflow = true
        | b + 1 => search x overflow b) i := by
  cases d <;> rw [search] <;> exact seek_iff x _ hi

/-- Overflow is exact on every wire. Only after ruling it out can we count on the
budgeted truth search to agree with ordinary circuit evaluation. -/
private theorem search_correct (w : Wire x.arity x.circuit.size) (d : ℕ) :
    let depth := x.circuit.program.wireDepthsWith Monotone.andCost w
    (search x true d w.toNat ↔ d < depth) ∧
      (depth ≤ d → (search x false d w.toNat ↔
        x.circuit.program.trace Monotone.interpretation x.input w = true)) := by
  induction w using x.circuit.program.wire_induction generalizing d with
  | input i =>
    have hi : i.val < wireCount x := i.isLt.trans_le (Nat.le_add_right ..)
    simp [search_step x true d hi, search_step x false d hi, stop, row_input]
  | gate k ih =>
    have hi : x.arity + k.val < wireCount x := Nat.add_lt_add_left k.isLt _
    simp only [Wire.toNat_gate, search_step x true d hi, search_step x false d hi, stop,
      child, row_gate, Program.trace_gate, Program.wireDepthsWith_gateWire,
      Program.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup]
    rcases he : x.circuit.program.lines k with ⟨op, args⟩
    rw [he] at ih
    dsimp only
    cases op with
    | const b =>
      erw [Monotone.toDeMorgan_const]
      simp [Monotone.signature]
    | or =>
      have h₀ := ih 0 d
      have h₁ := ih 1 d
      erw [Monotone.toDeMorgan_or]
      simp [Monotone.signature, List.ofFn_succ, sup_univ_fin_two,
        lt_max_iff, h₀.1, h₁.1]
      grind
    | and =>
      erw [Monotone.toDeMorgan_and]
      cases d with
      | zero => simp
      | succ d =>
        have h₀ := ih 0 d
        have h₁ := ih 1 d
        simp [Monotone.signature, List.ofFn_succ, sup_univ_fin_two,
          lt_max_iff, h₀.1, h₁.1]
        grind

section Readers

open ComputableInLogSpace

variable {α : Type} {enc : α ↪ List Bool} {c : α → MonotoneCircuitValueInstance} {i : α → ℕ}

private theorem wireCount_logSpace (hc : ComputableInLogSpace c enc encMonotoneCircuitValue) :
    ComputableInLogSpace (fun a => wireCount (c a)) enc encUnary :=
  unaryAdd (arity_logSpace hc) ((listLength.comp' (gateList_logSpace hc)).congr_fun
    fun a => (gateList_length (c a)).symm)

private theorem wire_logSpace (hc : ComputableInLogSpace c enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encNat) (h : ∀ a, i a ≤ wireCount (c a)) :
    ComputableInLogSpace i enc encUnary :=
  hi.toUnary_of_polyBounded ((wireCount_logSpace hc).polyBounded_length.mono fun a => by
    simpa using h a)

private theorem row_logSpace (hc : ComputableInLogSpace c enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun a => row (c a) (i a)) enc Boolean.encGate := by
  have hb := (bitsHeadD false).comp' (bitsDrop' (input_logSpace hc) hi)
  have ht : ComputableInLogSpace (fun a =>
      (Boolean.Op.const (((List.ofFn (c a).input)[i a]?).getD false), ([] : List ℕ)))
      enc Boolean.encGate := by
    refine ((of_finite (encIn := encBool) (encMid := Boolean.encGate)
      fun b => (Boolean.Op.const b, [])).comp' hb).congr_fun fun a => ?_
    simp [List.headD_eq_head?_getD]
  have hg := (optionGetD (encOut := Boolean.encGate) (.const false, [])).comp'
    (getElem?' (gateList_logSpace hc) (unarySub hi (arity_logSpace hc)))
  unfold row
  exact ite_decide (unaryLt hi (arity_logSpace hc)) ht hg

private theorem child_logSpace (hc : ComputableInLogSpace c enc encMonotoneCircuitValue)
    (hi : ComputableInLogSpace i enc encUnary) (j : ℕ) :
    ComputableInLogSpace (fun a => child (c a) (i a) j) enc encUnary :=
  wire_logSpace hc (((optionGetD 0).comp'
    (getElem?' (row_logSpace hc hi).snd' (.const j))).congr_fun
      fun _ => (List.getD_eq_getElem?_getD ..).symm) fun _ => child_le ..

end Readers

/-! ### The resource bound

Keep the input type general: the next search can start at a child computed from the
current edge query. This only changes the logspace readers, not the circuit encoding. -/

private def WireTest (p : MonotoneCircuitValueInstance → ℕ → Prop) : Prop :=
  ∀ {α : Type} {enc : α ↪ List Bool} {c : α → MonotoneCircuitValueInstance} {i : α → ℕ},
    ComputableInLogSpace c enc encMonotoneCircuitValue →
    ComputableInLogSpace i enc encUnary → {a | p (c a) (i a)} ∈ NL enc

open ComputableInLogSpace

private theorem seek_mem_NL {p : MonotoneCircuitValueInstance → ℕ → Prop}
    (hp : WireTest p) : WireTest (fun c => seek c (p c)) := by
  intro α enc c i hc hi
  let encE := encProd enc (encProd encUnary encUnary)
  have hx : ComputableInLogSpace (fun q : α × ℕ × ℕ => c q.1) encE encMonotoneCircuitValue :=
    hc.comp' (fst _ _)
  have hu : ComputableInLogSpace (fun q : α × ℕ × ℕ => q.2.1) encE encUnary := by logspace
  have hv : ComputableInLogSpace (fun q : α × ℕ × ℕ => q.2.2) encE encUnary := by logspace
  have hor : {q : α × ℕ × ℕ | (row (c q.1) q.2.1).1 = .or ∧
      (q.2.2 = child (c q.1) q.2.1 0 ∨ q.2.2 = child (c q.1) q.2.1 1)} ∈ NL encE :=
    L_subset_NL ⟨_, bool_and (equal (row_logSpace hx hu).fst' (.const .or))
      (bool_or (unaryEq hv (child_logSpace hx hu 0)) (unaryEq hv (child_logSpace hx hu 1))),
      fun _ => by simp⟩
  have hsink : {q : α × ℕ × ℕ | q.2.2 = wireCount (c q.1)} ∈ NL encE :=
    L_subset_NL ⟨_, unaryEq hv (wireCount_logSpace hx), fun _ => by simp⟩
  have hw := wireCount_logSpace hc
  exact reflTransGen_mem_NL (unaryAdd hw (.const 1)) hi hw
    (union_mem_NL hor (inter_mem_NL hsink (hp hx hu)))

private theorem stop_mem_NL (overflow : Bool) {p : MonotoneCircuitValueInstance → ℕ → Prop}
    (hp : WireTest p) : WireTest (fun c => stop c overflow (p c)) := by
  intro α enc c i hc hi
  have ht : {a | overflow = false ∧ (row (c a) (i a)).1 = .const true} ∈ NL enc :=
    L_subset_NL ⟨_, bool_and (.const (decide (overflow = false)))
      (equal (row_logSpace hc hi).fst' (.const (.const true))), fun _ => by simp⟩
  have ha : {a | (row (c a) (i a)).1 = .and} ∈ NL enc :=
    L_subset_NL ⟨_, equal (row_logSpace hc hi).fst' (.const .and), fun _ => by simp⟩
  have left := hp hc (child_logSpace hc hi 0)
  have right := hp hc (child_logSpace hc hi 1)
  cases overflow
  · exact union_mem_NL ht (inter_mem_NL ha (inter_mem_NL left right))
  · exact union_mem_NL ht (inter_mem_NL ha (union_mem_NL left right))

private theorem search_mem_NL (overflow : Bool) (d : ℕ) :
    WireTest (fun c => search c overflow d) := by
  induction d with
  | zero =>
    simp only [search]
    refine @seek_mem_NL (fun c => stop c overflow fun _ => overflow = true)
      (@stop_mem_NL overflow (fun _ _ => overflow = true) ?_)
    intro α enc c i _ _
    exact L_subset_NL ⟨_, .const overflow, fun _ => Iff.rfl⟩
  | succ d ih =>
    simp only [search]
    exact @seek_mem_NL (fun c => stop c overflow (search c overflow d))
      (@stop_mem_NL overflow (fun c => search c overflow d) ih)

/-- For every **fixed** `d`, evaluating the circuit and enforcing the AND-depth bound
is in `NL`. This does not give a single logspace machine taking `d` as an input. -/
theorem boundedAndDepth_mem_NL (d : ℕ) :
    boundedAndDepth d ∈ NL encMonotoneCircuitValue := by
  have hid : ComputableInLogSpace (fun x => x) encMonotoneCircuitValue encMonotoneCircuitValue :=
    ComputableInLogSpace.id
  have hout := wire_logSpace hid (output_logSpace hid) fun _ => (Wire.toNat_lt _).le
  have h (b : Bool) := search_mem_NL b d hid hout
  convert inter_mem_NL (compl_mem_NL (h true)) (h false) using 1
  ext x
  obtain ⟨hover, htruth⟩ := search_correct x (x.circuit.outputs 0) d
  simp only [boundedAndDepth, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
    Circuit.depthWith_eq_sup, sup_univ_fin_one, hover, not_lt]
  exact and_congr_right fun hd => (htruth hd).symm

end Cslib.Complexity.MonotoneCircuitValue
