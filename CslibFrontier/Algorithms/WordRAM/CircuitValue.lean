/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CircuitValue.Sweep
import CslibFrontier.Algorithms.WordRAM.DFS.ForwardDFS
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Foundations.Data.List.SumBounds
import Mathlib.Data.List.GetD

/-!
# Linear-time circuit evaluation from incoming neighbor lists

Put the operation tags and the root number just after the dependency graph. The only values
provided are the assigned bits at the leaves. The search writes the supplier-first order
directly; the sweep overwrites the search flags with answers.

The list lengths can differ. Their sum is the wire count `M`. With distinct suppliers
per gate, `N` gates have at most `N²` wires, so the workspace fits in logarithmic words.
`Cslib.WordRAM.Runs.bounded_init` bounds every intermediate word from the input bound.
Addresses are register values. At the chosen width, `Cslib.WordRAM.two_pow_logWidth_le`
therefore bounds the number of addressable cells by `64 * (N + 1) ^ 2`.

## Main definitions

* `Cslib.Algorithms.WordRAM.CircuitValue.encode`: incoming lists, labels and root.
* `Cslib.Algorithms.WordRAM.CircuitValue.program`: one program for all input sizes.

## Main results

* `Cslib.Algorithms.WordRAM.CircuitValue.answers`: a logarithmic word size suffices for
  linear-time evaluation of a rooted acyclic Boolean circuit in any numbering.

## References

* [Neil Immerman, *Descriptive Complexity*, Exercise 2.28, p. 47][Immerman1999].
-/

public section

namespace Cslib.Algorithms.WordRAM.CircuitValue

open Cslib.WordRAM Cslib.Circuits DFS DFS.Reg Cslib.Algorithms.Lean.DFS
open Cslib.Circuits.Boolean.Unbounded (signature interpretation)

variable (c : CyclicCircuit signature 0 1)

/-- The two counts, `N + 1` offsets, all supplier lists concatenated in gate-number order,
one tag per gate and the requested gate number. No evaluation order is supplied. -/
@[expose] def encode : List ℕ :=
  (graph c).encodeCSR ++ (List.ofFn (fun u => tag (c.lines u).op) ++ [(root c).val])

private theorem inputFits {w : ℕ} (hf : Fits w (graph c).wordBound) :
    InputFits w (encode c) := by
  have hg := (graph c).inputFits_encodeCSR hf
  have hn : (graph c).n = c.size := rfl
  unfold DFS.Graph.wordBound at hf
  constructor
  · rw [encode, List.length_append, List.length_append, List.length_ofFn, List.length_singleton,
      DFS.Graph.length_encodeCSR]
    fits
  intro x hx
  simp only [encode, List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
  rcases hx with h | ⟨i, rfl⟩ | rfl
  · exact hg.2 x h
  · cases (c.lines i).op <;> simp only [tag] <;> fits
  · have := (root c).isLt
    fits

attribute [local wram_arith] kOffAddr kEdgeAddr kRevOffAddr kVisAddr kOrdAddr kStkAddr kTopAddr

private theorem graphAt :
    CSRAt c.suppliers (kOffAddr 3) (kEdgeAddr 3 c.size) (Data.init (encode c) : Data 28).mem := by
  have hp (a : ℕ) (ha : 0 < a) (hb : a ≤ (graph c).encodeCSR.length) :
      (Data.init (encode c) : Data 28).mem a =
        (Data.init (graph c).encodeCSR : Data 28).mem a := by
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    rw [Data.init_mem_succ, Data.init_mem_succ, encode, List.getD_append _ _ _ _ (by omega)]
  have hl : (graph c).encodeCSR.length = 2 + (c.size + 1) + csrOffset c.suppliers c.size :=
    (graph c).length_encodeCSR
  exact CSRAt.of_eqOn (adj := c.suppliers) (graph c).csrAt_init
    (fun u hu => hp _ (by wram_omega) (by wram_omega))
    (fun j hj => hp _ (by wram_omega) (by wram_omega))

private theorem tagBase :
    (graph c).encodeCSR.length + 1 = kRevOffAddr 3 c.size (graph c).m := by
  rw [DFS.Graph.length_encodeCSR, kRevOffAddr]
  have : (graph c).n = c.size := rfl
  omega

private theorem tagAt (u : Fin c.size) :
    (Data.init (encode c) : Data 28).mem (kRevOffAddr 3 c.size (graph c).m + u.val) =
      tag (c.lines u).op := by
  rw [Data.init_mem_slice (encode c) (graph c).encodeCSR (List.ofFn fun v => tag (c.lines v).op)
    [(root c).val] (i := u.val) (addr := kRevOffAddr 3 c.size (graph c).m + u.val)
    rfl (by simp) (by rw [tagBase]), List.getElem_ofFn]

private theorem rootAt :
    (Data.init (encode c) : Data 28).mem (kRevOffAddr 3 c.size (graph c).m + c.size) =
      (root c).val := by
  rw [← tagBase, encode, Data.init_mem_append, List.getD_append_right _ _ _ _ (by simp)]
  simp

-- The unused transpose-offset area holds the tags and the root. The root register and
-- the base registers survive the search; only the search stack and two arrays are written.
private def setup : Code .standard 28 := ram[
  cOne ← #1; cThree ← #3;
  nVerts ← *cOne; addr ← cOne + cOne; curB ← *addr;
  offB ← cThree; edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  revOffB ← edgeB + curB; addr ← revOffB + nVerts; outReg ← *addr;
  visB ← addr + nVerts; visB ← visB + curB; visB ← visB + cOne; visB ← visB + cOne;
  finB ← visB + nVerts; stkB ← finB + nVerts; stkB ← stkB + nVerts ]

private theorem setup_spec {w : ℕ} (hf : Fits w (graph c).wordBound) :
    ∃ x, ExecWithin w setup (Data.init (encode c)) x 18 ∧
      x.mem = (Data.init (encode c) : Data 28).mem ∧
      x.regs nVerts = c.size ∧ x.regs outReg = (root c).val ∧
      x.regs revOffB = kRevOffAddr 3 c.size (graph c).m ∧
      DfsRegs (kOffAddr 3) (kEdgeAddr 3 c.size) (kVisAddr 3 c.size (graph c).m)
        (kOrdAddr 3 c.size (graph c).m) (kStkAddr 3 c.size (graph c).m) x := by
  have hn : (Data.init (encode c) : Data 28).mem 1 = c.size := rfl
  have hm : (Data.init (encode c) : Data 28).mem 2 = (graph c).m := rfl
  have hr := rootAt c
  unfold kRevOffAddr at hr
  change Fits w (16 * (c.size + (graph c).m + 1)) at hf
  wram_exec [setup, Data.init_regs, hn, hm, hr]
  refine ⟨rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    wram_simp [Data.init_regs, hn, hm, hr] <;> wram_omega

private def code : Code .standard 28 := setup.seq (forwardDFSCode.seq evalCode)

/-- A fixed program: find a supplier-first order, evaluate in that order and halt with
the requested gate value. -/
def program : Cslib.WordRAM.Program .standard 28 := code.program outReg

/-- The program does not consult the word width. -/
theorem not_readsWidth_program : ¬ program.ReadsWidth := by
  have hs : ¬ setup.ReadsWidth := by decide +kernel
  exact Code.not_readsWidth_program (c := code)
    (not_or.mpr ⟨hs, not_or.mpr ⟨not_readsWidth_forwardDFSCode, not_readsWidth_evalCode⟩⟩) outReg

/-- No instruction of the program samples a random word. -/
theorem isRandFree_program : program.IsRandFree := by
  have hs : setup.IsRandFree := by decide +kernel
  exact Code.isRandFree_program.2 ⟨hs, isRandFree_forwardDFSCode, isRandFree_evalCode⟩

private theorem code_answers (ha : Relation.Acyclic (Edge c.suppliers)) {w : ℕ}
    (hf : Fits w (graph c).wordBound) :
    code.Answers outReg w (encode c)
      (∃ t : Fin c.size → Bool, (∀ u, (c.lines u).eval interpretation Fin.elim0 t = t u) ∧
        t (root c) = true) (103 * c.size + 49 * (graph c).m + 34) := by
  obtain ⟨x, hx, hmem, hn, hr, hl, hregs⟩ := setup_spec c hf
  have hpos : 0 < c.size := Nat.zero_lt_of_lt (root c).isLt
  have htop := (graph c).fits_top hf
  change Fits w (16 * (c.size + (graph c).m + 1)) at hf
  obtain ⟨y, hy, hlen, hfinish, hcsr, hkeep, hfr⟩ :=
    forwardDFSCode_spec hpos c.suppliers 3 (graph c).m le_rfl htop hregs hn
      (by rw [hmem]; exact graphAt c)
  have hreg := dfsRegs_of_frame hregs hfr
  have htag := (hfr revOffB (by decide)).trans hl
  let order := (topologicalSort c.suppliers (List.finRange c.size)).reverse
  have ho : IsTopologicalOrder c.suppliers order.reverse := by
    simp only [order, List.reverse_reverse]
    exact (isTopologicalOrder_topologicalSort_iff List.mem_finRange).mpr ha
  have harray (k : ℕ) (hk : k < order.length) :
      y.mem (y.regs finB + k) = order[k].val := by
    unfold order at hk ⊢
    rw [List.length_reverse, hlen] at hk
    have hget := hfinish (c.size - 1 - k) (by omega)
    rw [show c.size - 1 - (c.size - 1 - k) = k by omega] at hget
    rw [hreg.hfin, hget, List.getElem_reverse]
    congr 2
    omega
  have hlabels (u : Fin c.size) : y.mem (y.regs revOffB + u.val) = tag (c.lines u).op := by
    rw [htag, hkeep _ (by wram_omega), hmem]
    exact tagAt c u
  obtain ⟨z, hz, hout⟩ := evalCode_spec c (w := w) order ho hreg.czero hreg.cone
    ((hfr nVerts (by decide)).trans hn) ((hfr outReg (by decide)).trans hr)
    (by rw [hreg.hoff, hreg.hvis]; wram_omega) (by rw [hreg.hedge, hreg.hvis]; wram_omega)
    (by rw [htag, hreg.hvis]; wram_omega) (by rw [hreg.hvis, hreg.hfin]; wram_omega)
    (by rw [hreg.hfin]; wram_omega) (by rw [hreg.hoff, hreg.hedge]; exact hcsr)
    hlabels harray
  exact ⟨z, (hx.seq (hy.seq hz)).mono (by omega), hout⟩

private theorem fits_of_simple (hs : ∀ u, (c.suppliers u).Nodup) :
    Fits (4 + logWidth 2 c.size) (graph c).wordBound := by
  have hn : 0 < c.size := Nat.zero_lt_of_lt (root c).isLt
  have hm : (graph c).m ≤ c.size ^ 2 := by
    change csrOffset c.suppliers c.size ≤ _
    rw [csrOffset_eq_outDegreeSum, outDegreeSum]
    simpa [pow_two] using List.sum_map_le_length_mul (l := List.finRange c.size)
      (f := fun u => (c.suppliers u).length) (c := c.size)
      (fun u _ => by simpa using (hs u).length_le_card)
  rw [fits_iff, pow_add]
  change 16 * (c.size + (graph c).m + 1) < _
  have h₂ : c.size + (graph c).m + 1 < (c.size + 1) ^ 2 := by
    simp only [pow_two, Nat.add_mul, Nat.mul_add, one_mul, mul_one] at hm ⊢
    omega
  exact Nat.mul_lt_mul_of_pos_left (h₂.trans_le (two_pow_logWidth_ge_pow 2 _)) (by decide : 0 < 16)

/-- **Circuit value in linear time** [Immerman1999, Exercise 2.28, p. 47]. For an acyclic
circuit with distinct incoming neighbors, the list encoding fits at logarithmic width and
the fixed program halts with the bit at the selected gate. The bound includes register setup,
finding the order, reading every argument, returning the answer and the final `halt`. -/
theorem answers (ha : Relation.Acyclic (Edge c.suppliers)) (hs : ∀ u, (c.suppliers u).Nodup) :
    let w := 4 + logWidth 2 c.size
    InputFits w (encode c) ∧
      program.Answers w (encode c)
        (∃ t : Fin c.size → Bool, (∀ u, (c.lines u).eval interpretation Fin.elim0 t = t u) ∧
          t (root c) = true) (103 * c.size + 49 * (graph c).m + 35) := by
  have hf := fits_of_simple c hs
  exact ⟨inputFits c hf, (code_answers c ha hf).program⟩

-- Gate 1 reads both lower and higher numbers. The two negations share the false leaf.
private abbrev shared : CyclicCircuit signature 0 1 where
  size := 5
  lines
    | 0 => ⟨.not, fun _ => .gate 3⟩
    | 1 => ⟨.and 3, fun j => if j = 0 then .gate 0 else if j = 1 then .gate 2 else .gate 4⟩
    | 2 => ⟨.not, fun _ => .gate 3⟩
    | 3 => ⟨.or 0, Fin.elim0⟩
    | 4 => ⟨.and 0, Fin.elim0⟩
  outputs _ := .gate 1

private example :
    program.Answers 10 [5, 5, 0, 1, 4, 5, 5, 5, 3, 0, 2, 4, 3, 2, 1, 2, 0, 1, 1] True 795 := by
  have ho : IsTopologicalOrder shared.suppliers [1, 0, 2, 3, 4] :=
    ⟨by decide, by decide, by decide⟩
  apply (answers shared ho.acyclic (by decide)).2.congr
  exact iff_true_intro ⟨fun i => decide (i ≠ 3), by decide, rfl⟩

-- With parallel wires, even the wire count can overflow the width chosen from two gates.
private abbrev parallel : CyclicCircuit signature 0 1 where
  size := 2
  lines
    | 0 => ⟨.or 256, fun _ => .gate 1⟩
    | 1 => ⟨.and 0, Fin.elim0⟩
  outputs _ := .gate 0

private example :
    Relation.Acyclic (Edge parallel.suppliers) ∧
    ¬InputFits (4 + logWidth 2 parallel.size) (encode parallel) := by
  have ho : IsTopologicalOrder parallel.suppliers [0, 1] :=
    ⟨by decide, by decide, by decide +kernel⟩
  exact ⟨ho.acyclic, by decide +kernel⟩

end Cslib.Algorithms.WordRAM.CircuitValue
