/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Nat.Dist
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.LogSpace

/-!
# How many gates evaluate to true?

How well can a logarithmic-space machine estimate the number of true gates in a Boolean
circuit? Every gate counts once, even a constant or a gate the output never uses. Inputs
do not vote. With `g` gates, an additive error of `g/2` is always possible: round `g/2`
towards the first gate's vote. A fixed fraction smaller than `1/2` suffices to recover
the designated output of an arbitrary circuit after the following transformation.

For a circuit with `g` gates and output wire `w`, append `g * k + 1` copies of `AND(w, w)`.
Writing the copies requires only the wire number, not its value. At most the original `g`
gates can disagree with the output. The extra copy gives even a bare input wire one vote.
Thus it suffices to distinguish the two extremes. For instance, a strict majority test
does so, even though it returns just one bit. It rejects ties, including the empty vote.

This is a direct argument on the ordinary circuit value encoding, starting from
`Cslib.Complexity.CircuitValue.logSpaceHard`. The idea of enlarging the circuit to recover
its output appears in [Greenlaw, Hoover and Ruzzo, A.1.11][GreenlawHooverRuzzo1995],
where it is attributed to Serna. Their problem takes an accuracy parameter as input and
asks for a one-sided estimate relative to the true count. Here the error is two-sided,
measured against the total number of gates, and the fraction is fixed before the input.

## Main definitions

* `Cslib.Complexity.CircuitValueInstance.trueGateCount`: number of true gates.
* `Cslib.Complexity.StrictGateMajority`: circuits with more true gates than false gates.

## Main results

* `Cslib.Complexity.CircuitValue.exists_trueGateEstimate_iff`: for each fixed error fraction
  below half, a deterministic logspace binary estimate exists exactly when `P = L`.
* `Cslib.Complexity.CircuitValue.logSpaceHard_of_trueGateGap`: for fixed `k ≥ 3`, every
  separator of true fractions at least `1 - 1/k` from those at most `1/k` on nonempty
  gate lists is `P`-hard.
* `Cslib.Complexity.StrictGateMajority.logSpaceComplete`: strict gate majority is `P`-complete
  under logarithmic-space many-one reductions.

## References

* [R. Greenlaw, H. J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation:
  P-Completeness Theory*, A.1.11, pp. 125–126][GreenlawHooverRuzzo1995]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-- Number of true internal gates, including constants and unused gates but not inputs. -/
@[expose] def CircuitValueInstance.trueGateCount (x : CircuitValueInstance) : ℕ :=
  BitString.weight (x.circuit.program.eval interpretation x.input)

/-- More than half of the internal gates evaluate to true. Ties and zero gates fail. -/
def StrictGateMajority : Set CircuitValueInstance :=
  {x | x.circuit.size < 2 * x.trueGateCount}

@[simp] theorem mem_StrictGateMajority {x : CircuitValueInstance} :
    x ∈ StrictGateMajority ↔ x.circuit.size < 2 * x.trueGateCount :=
  Iff.rfl

private theorem raw_logSpace :
    ComputableInLogSpace
      (fun x : CircuitValueInstance => ((x.arity, x.circuit.code), List.ofFn x.input))
      encCircuitValue (encProd (encProd encUnary encCode) encBits) :=
  .of_eq fun _ => rfl

private theorem gateCount_logSpace :
    ComputableInLogSpace (fun x : CircuitValueInstance => x.circuit.size)
      encCircuitValue encUnary :=
  (ComputableInLogSpace.listLength.comp' raw_logSpace.fst'.snd'.fst').congr_fun
    fun x => x.circuit.length_code_fst.symm

private def votes (x : CircuitValueInstance) : List Bool :=
  List.ofFn (x.circuit.program.eval interpretation x.input)

private theorem votes_polyTime : ComputableInPolyTime votes encCircuitValue encBits := by
  have hvalues := Boolean.computableInPolyTime_evalCode raw_logSpace.snd'.computableInPolyTime
    raw_logSpace.fst'.snd'.fst'.computableInPolyTime
  have h := ComputableInPolyTime.bitsDropWithInput hvalues
    raw_logSpace.fst'.fst'.computableInPolyTime
  change ComputableInPolyTime (fun x : CircuitValueInstance =>
    (evalCode interpretation false (List.ofFn x.input) x.circuit.program.code).drop x.arity)
    encCircuitValue encBits at h
  unfold votes
  simpa only [Program.evalCode_code, List.drop_left' List.length_ofFn] using h

namespace CircuitValue

private def copyLayer (m : ℕ) : Program signature 1 m :=
  Program.ofLines fun _ => ⟨.and, fun _ => .input 0⟩

variable {n g : ℕ} (p : Program signature n g) (w : Wire n g)

private def copies (m : ℕ) : Program signature n (g + m) :=
  p.append (fun _ => w) (copyLayer m)

private theorem weight_copies (m : ℕ) (x : BitString n) :
    BitString.weight ((copies p w m).eval interpretation x) =
      BitString.weight (p.eval interpretation x) + m * (p.trace interpretation x w).toNat := by
  have old (i : Fin g) : (copies p w m).eval interpretation x (i.castAdd m) =
      p.eval interpretation x i :=
    p.trace_append_castAdd (fun _ => w) interpretation x (copyLayer m) (.gate i)
  have new (i : Fin m) : (copies p w m).eval interpretation x (Fin.natAdd g i) =
      p.trace interpretation x w := by
    refine (p.trace_append_appendedWire (fun _ => w) interpretation x
      (copyLayer m) (.gate i)).trans ?_
    rw [Program.trace_gate, copyLayer, Program.lines_ofLines]
    simp [interpretation]
  simp [BitString.weight_eq_sum_toNat, Fin.sum_univ_add, old, new]

private theorem code_copies (m : ℕ) :
    (copies p w m).code = p.code ++ List.replicate m (Op.and, [w.toNat, w.toNat]) := by
  have code : (copyLayer m).code = List.replicate m (Op.and, [0, 0]) := by
    rw [Program.code_eq_ofFn_lines]
    simp only [copyLayer, Program.lines_ofLines]
    exact List.ofFn_const m (Op.and, [0, 0])
  rw [copies, Program.code_append, code, List.map_replicate]
  rfl

private def pad (k : ℕ) (x : CircuitValueInstance) : CircuitValueInstance where
  arity := x.arity
  input := x.input
  circuit := {
    program := copies x.circuit.program (x.circuit.outputs 0) (x.circuit.size * k + 1)
    outputs := fun j => (x.circuit.outputs j).castAdd (x.circuit.size * k + 1) }

open ComputableInLogSpace in
private theorem pad_logSpace (k : ℕ) :
    ComputableInLogSpace (pad k) encCircuitValue encCircuitValue := by
  have hg := raw_logSpace.fst'.snd'.fst'
  have ho := raw_logSpace.fst'.snd'.snd'
  have hw : ComputableInLogSpace (fun x : CircuitValueInstance => (x.circuit.outputs 0).toNat)
      encCircuitValue encNat :=
    (listHeadD 0).comp' ho
  have hline : ComputableInLogSpace (fun x : CircuitValueInstance =>
      (Op.and, [(x.circuit.outputs 0).toNat, (x.circuit.outputs 0).toNat]))
      encCircuitValue encGate := by logspace
  have hm := unaryAdd (unaryMulConst k gateCount_logSpace) (.const 1)
  have hcopies := hm.map_range (hline.comp' (fst encCircuitValue encUnary))
  refine (pair (pair raw_logSpace.fst'.fst' (pair (hg.listAppend hcopies) ho))
    raw_logSpace.snd').congr fun x => ?_
  rw [encCircuitValue_apply]
  simp only [pad, Circuit.code, code_copies, Wire.toNat_castAdd, List.map_const',
    List.length_range]

/-- **Separating overwhelmingly true from overwhelmingly false circuits is `P`-hard.**
For fixed `k = d + 3`, accept when at most `1/k` of the gates are false and reject when
at most `1/k` are true. There is no condition on intermediate fractions or on zero-gate
circuits. Smaller factors would require both answers on a two-gate tie. -/
theorem logSpaceHard_of_trueGateGap {d : ℕ} {A : Set CircuitValueInstance}
    (hsep : ∀ x : CircuitValueInstance, 0 < x.circuit.size →
      ((x.circuit.size - x.trueGateCount) * (d + 3) ≤ x.circuit.size → x ∈ A) ∧
      (x.trueGateCount * (d + 3) ≤ x.circuit.size → x ∉ A)) :
    LogSpaceHard @P encCircuitValue A := by
  let k := d + 3
  refine logSpaceHard.trans ⟨pad k, pad_logSpace k, fun x => ?_⟩
  have hsize : (pad k x).circuit.size = x.circuit.size + (x.circuit.size * k + 1) := rfl
  obtain ⟨hyes, hno⟩ := hsep (pad k x) (by omega)
  have hcount : (pad k x).trueGateCount = x.trueGateCount +
      (x.circuit.size * k + 1) * (x.circuit.eval interpretation x.input 0).toNat :=
    weight_copies x.circuit.program (x.circuit.outputs 0) _ x.input
  have hbound {r : ℕ} (hr : r ≤ x.circuit.size) :
      r * k ≤ x.circuit.size + (x.circuit.size * k + 1) :=
    (Nat.mul_le_mul_right k hr).trans ((Nat.le_succ _).trans (Nat.le_add_left _ _))
  rw [mem_CircuitValue]
  constructor
  · intro h
    apply hyes
    rw [hsize, hcount, h, Bool.toNat_true, Nat.mul_one, Nat.add_sub_add_right]
    exact hbound (Nat.sub_le _ _)
  · intro ha
    cases h : x.circuit.eval interpretation x.input 0 with
    | true => rfl
    | false =>
      refine (hno ?_ ha).elim
      rw [hsize, hcount, h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      exact hbound (BitString.weight_le_length _)

/-! ### Estimating the number of true gates -/

open ComputableInLogSpace

-- If the wrong votes and the error together account for less than half the gates,
-- comparing the estimate with the midpoint recovers the output.
private theorem error_lt_half {a b g r e : ℕ} (h : 2 * a < b) (hg : 0 < g)
    (hr : r * (2 * b + 3) ≤ g) (he : b * e ≤ a * g) :
    2 * (r + e) < g := by
  have hminor : b * (2 * r) < g := by
    rcases Nat.eq_zero_or_pos r with rfl | hp
    · simpa using hg
    · rw [Nat.mul_comm, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 2] at hr
      omega
  have hmargin := Nat.mul_le_mul_right g (show 2 * a + 1 ≤ b from h)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmargin
  refine Nat.lt_of_mul_lt_mul_left (show b * (2 * (r + e)) < b * g from ?_)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 2 e]
  omega

private theorem eq_L_of_estimate {a b : ℕ} (h : 2 * a < b) (f : CircuitValueInstance → ℕ)
    (hf : ComputableInLogSpace f encCircuitValue encNat)
    (he : ∀ x, b * Nat.dist (f x) x.trueGateCount ≤ a * x.circuit.size)
    {α : Type} (enc : α ↪ List Bool) : P enc = L enc := by
  let A := {x : CircuitValueInstance | x.circuit.size < 2 * f x}
  have hA : LogSpaceHard @P encCircuitValue A := by
    apply logSpaceHard_of_trueGateGap (d := 2 * b)
    intro x hx
    simp only [A, Set.mem_ofPred_eq]
    constructor <;> intro hr
    all_goals
      have hm := error_lt_half h hx hr (he x)
      unfold Nat.dist at hm
      omega
  have hfu : ComputableInLogSpace f encCircuitValue encUnary := by
    refine hf.toUnary_of_polyBounded
      ((unaryMulConst 2 gateCount_logSpace).polyBounded_length.mono fun x => ?_)
    have he' := he x
    have hdist : Nat.dist (f x) x.trueGateCount ≤ x.circuit.size :=
      Nat.le_of_mul_le_mul_left (he'.trans (Nat.mul_le_mul_right _ (by omega : a ≤ b))) (by omega)
    have ht : x.trueGateCount ≤ x.circuit.size := BitString.weight_le_length _
    simp only [encUnary_apply, List.length_replicate]
    unfold Nat.dist at hdist
    omega
  have hL : A ∈ L encCircuitValue :=
    ⟨_, unaryLt gateCount_logSpace (unaryMulConst 2 hfu), fun x => by simp [A, Nat.mul_comm]⟩
  exact Set.Subset.antisymm (hA.subset_L hL enc) L_subset_P

-- The class equality concerns decisions, not functions. Query one gate at a time.
private theorem exactCount_of_eq_L (h : ∀ {α : Type} (enc : α ↪ List Bool), P enc = L enc) :
    ComputableInLogSpace CircuitValueInstance.trueGateCount encCircuitValue encNat := by
  let bit (p : CircuitValueInstance × ℕ) := (votes p.1).getD p.2 false
  have hbit : ComputableInLogSpace bit (encProd encCircuitValue encUnary) encBool := by
    have hP : {p | bit p = true} ∈ P (encProd encCircuitValue encUnary) := by
      have hv := votes_polyTime
      refine ⟨bit, ?_, fun _ => Iff.rfl⟩
      unfold bit
      fun_prop
    rw [h] at hP
    obtain ⟨f, hf, hiff⟩ := hP
    exact hf.congr_fun fun p => Bool.eq_iff_iff.mpr (hiff p)
  have hvotes : ComputableInLogSpace votes encCircuitValue encBits := by
    refine (gateCount_logSpace.mapToBits_range hbit).congr_fun fun x => ?_
    have hlen : (votes x).length = x.circuit.size := List.length_ofFn
    simpa only [hlen] using (List.map_getD_range (votes x) false).symm
  exact ((bitsCount true).comp' hvotes).unaryToBinary.congr_fun fun x =>
    (BitString.count_true_ofFn _).symm

/-! ### At half the number of gates, a single vote settles the rounding -/

private def firstGate (x : CircuitValueInstance) : Op × List ℕ :=
  x.circuit.program.code.getD 0 (.const false, [])

private def firstVote (x : CircuitValueInstance) : Bool :=
  interpretation (firstGate x).1 fun i =>
    (List.ofFn x.input).getD ((firstGate x).2.getD i.val 0) false

private theorem firstVote_eq (x : CircuitValueInstance) (h : 0 < x.circuit.size) :
    firstVote x = x.circuit.program.eval interpretation x.input ⟨0, h⟩ := by
  let i : Fin x.circuit.size := ⟨0, h⟩
  have hg : firstGate x = (x.circuit.program.lines i).code :=
    x.circuit.program.getD_code i (Op.const false, [])
  change firstVote x = x.circuit.program.trace interpretation x.input (.gate i)
  rw [Program.trace_gate, firstVote, hg]
  simp only [Line.code, List.getD_ofFn]
  apply congrArg (interpretation (x.circuit.program.lines i).op)
  funext a
  cases hw : (x.circuit.program.lines i).wires a with
  | input j => exact List.getD_ofFn x.input j false
  | gate j =>
    exact (Nat.not_lt_zero j.val (x.circuit.program.lt_of_lines_wires_eq_gate i a j hw)).elim

private def halfEstimate (x : CircuitValueInstance) : ℕ :=
  (x.circuit.size + (firstVote x).toNat) / 2

private theorem halfEstimate_logSpace :
    ComputableInLogSpace halfEstimate encCircuitValue encNat := by
  have hgate : ComputableInLogSpace firstGate encCircuitValue encGate := by
    unfold firstGate
    simp only [List.getD_eq_getElem?_getD]
    exact (optionGetD (Op.const false, [])).comp'
      (raw_logSpace.fst'.snd'.fst'.getElem?' (.const 0))
  let arg (x : CircuitValueInstance) (i : ℕ) :=
    (List.ofFn x.input).getD ((firstGate x).2.getD i 0) false
  have harg (i : ℕ) : ComputableInLogSpace (fun x => arg x i) encCircuitValue encBool := by
    have hi := (optionGetD 0).comp' (hgate.snd'.getElem?' (.const i))
    simp only [arg, List.getD_eq_getElem?_getD]
    exact (optionGetD false).comp'
      (computableInLogSpace_bitsGetElem?.comp' (pair raw_logSpace.snd' hi))
  let vote : Op × Bool × Bool → ℕ := fun (op, b, c) =>
    (interpretation op fun j => if j.val = 0 then b else c).toNat
  have hv : ComputableInLogSpace (fun x => (firstVote x).toNat) encCircuitValue encUnary := by
    refine ((of_finite (encIn := encProd encOp (encProd encBool encBool))
      (encMid := encUnary) vote).comp' (pair hgate.fst' (pair (harg 0) (harg 1)))).congr_fun
        fun x => ?_
    change (interpretation (firstGate x).1 (fun j => arg x j.val)).toNat =
      (interpretation (firstGate x).1 (fun j => if j.val = 0 then arg x 0 else arg x 1)).toNat
    cases (firstGate x).1 <;> rfl
  have hg := gateCount_logSpace
  exact unaryToBinary (by logspace [halfEstimate])

private theorem halfEstimate_bound {g : ℕ} (v : BitString g) (b : Bool)
    (h : ∀ hg : 0 < g, b = v ⟨0, hg⟩) :
    2 * Nat.dist ((g + b.toNat) / 2) (BitString.weight v) ≤ g := by
  have hb := Bool.toNat_le b
  unfold Nat.dist
  cases g with
  | zero =>
    have := BitString.weight_le_length v
    omega
  | succ g =>
    have hfirst : b = v 0 := h (Nat.succ_pos g)
    rw [BitString.weight_cons_succ, ← hfirst]
    have := BitString.weight_le_length (fun i : Fin g => v i.succ)
    omega

/-- **Sharp additive error threshold for the number of true gates.** For fixed `a` and
`b > 0`, let `t` be the true count among `g` gates. A deterministic logspace machine can
return a binary natural `z` satisfying `|z - t| ≤ a * g / b` on every instance exactly when
`2 * a ≥ b` or `P = L`. In particular `g = 0` requires `z = 0`. For `b = 0` the
division-free error condition is vacuous. -/
theorem exists_trueGateEstimate_iff (a b : ℕ) :
    (∃ f : CircuitValueInstance → ℕ, ComputableInLogSpace f encCircuitValue encNat ∧
      ∀ x, b * Nat.dist (f x) x.trueGateCount ≤ a * x.circuit.size) ↔
      b ≤ 2 * a ∨ ∀ {α : Type} (enc : α ↪ List Bool), P enc = L enc := by
  constructor
  · rintro ⟨f, hf, he⟩
    exact (le_or_gt b (2 * a)).imp_right fun h {α} enc => eq_L_of_estimate h f hf he enc
  · rintro (h | h)
    · refine ⟨_, halfEstimate_logSpace, fun x => ?_⟩
      have he : 2 * Nat.dist (halfEstimate x) x.trueGateCount ≤ x.circuit.size :=
        halfEstimate_bound (x.circuit.program.eval interpretation x.input) (firstVote x)
          (firstVote_eq x)
      refine (Nat.mul_le_mul_right _ h).trans ?_
      rw [Nat.mul_comm 2 a, Nat.mul_assoc]
      exact Nat.mul_le_mul_left a he
    · refine ⟨_, exactCount_of_eq_L h, fun x => ?_⟩
      rw [Nat.dist_eq_zero rfl, Nat.mul_zero]
      exact Nat.zero_le _

-- The same five gates can all be true or all be false. No fixed rounding works for both.
private example (b : Bool) :
    let x := pad 3 ⟨1, ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩, fun _ => b⟩
    x.circuit.size = 5 ∧ x.trueGateCount = (if b then 0 else 5) ∧
      halfEstimate x = (if b then 2 else 3) := by
  dsimp only [pad, CircuitValueInstance.trueGateCount, halfEstimate, firstVote, firstGate]
  rw [weight_copies, ← BitString.count_true_ofFn, code_copies]
  cases b <;> decide +kernel

end CircuitValue

namespace StrictGateMajority

/-- Evaluate the code, drop the input prefix and take a strict majority of the remaining bits. -/
theorem mem_P : StrictGateMajority ∈ P encCircuitValue := by
  refine ⟨_, ComputableInPolyTime.bitsStrictMajorityWithInput votes_polyTime, fun x => ?_⟩
  simp only [mem_StrictGateMajority, CircuitValueInstance.trueGateCount, votes,
    BitString.listStrictMajority_eq_decide_count, List.length_ofFn, BitString.count_true_ofFn,
    decide_eq_true_eq]

/-- Strict majority separates the two extremes for every admissible factor. -/
private theorem separates_trueGateGap (d : ℕ) (x : CircuitValueInstance)
    (hx : 0 < x.circuit.size) :
    ((x.circuit.size - x.trueGateCount) * (d + 3) ≤ x.circuit.size → x ∈ StrictGateMajority) ∧
    (x.trueGateCount * (d + 3) ≤ x.circuit.size → x ∉ StrictGateMajority) := by
  simp only [mem_StrictGateMajority, Nat.mul_add]
  omega

/-- **Strict gate majority is `P`-complete** under logarithmic-space many-one reductions. -/
theorem logSpaceComplete : LogSpaceComplete @P encCircuitValue StrictGateMajority :=
  ⟨mem_P, CircuitValue.logSpaceHard_of_trueGateGap (separates_trueGateGap 0)⟩

-- The input is the output, but only the unused constant votes.
private example (b : Bool) :
    let x : CircuitValueInstance :=
      ⟨1, ⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .input 0⟩, fun _ => !b⟩
    x.circuit.size = 1 ∧ x.trueGateCount = b.toNat ∧ (x ∈ StrictGateMajority ↔ b = true) := by
  simp only [mem_StrictGateMajority, CircuitValueInstance.trueGateCount,
    ← BitString.count_true_ofFn]
  cases b <;> decide

private example :
    let x : CircuitValueInstance :=
      ⟨1, ⟨.gate (.gate .empty ⟨.const true, Fin.elim0⟩) ⟨.const false, Fin.elim0⟩,
        fun _ => .input 0⟩, fun _ => true⟩
    x.circuit.size = 2 ∧ x.trueGateCount = 1 ∧ x ∉ StrictGateMajority := by
  simp only [mem_StrictGateMajority, CircuitValueInstance.trueGateCount,
    ← BitString.count_true_ofFn]
  decide

private example :
    let x : CircuitValueInstance := ⟨1, Circuit.id signature 1, fun _ => true⟩
    x ∉ StrictGateMajority ∧ CircuitValue.halfEstimate x = 0 := by
  simp only [mem_StrictGateMajority, CircuitValueInstance.trueGateCount,
    ← BitString.count_true_ofFn]
  decide

end StrictGateMajority

end Cslib.Complexity
